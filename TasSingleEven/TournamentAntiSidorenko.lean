/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Digraph

variable {V W : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

/--
An **orientation** of an undirected simple graph `H` is a digraph `D` whose edges
are obtained by directing each edge of `H` in exactly one direction.
-/
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/--
The type of digraph homomorphisms `D →g D'`.
A function `f : V → W` is a digraph homomorphism if `D.Adj u v → D'.Adj (f u) (f v)`.
Note that `f` is a general mapping and is not required to be injective.
-/
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

noncomputable instance (D : Digraph V) (D' : Digraph W) [DecidableRel D.Adj] [DecidableRel D'.Adj] :
    Fintype (D →g D') :=
  Fintype.ofInjective (fun f => f.toFun) (fun f g h => by cases f; cases g; congr)

/--
The number of homomorphisms from a digraph `D` to a digraph `D'`.
-/
noncomputable def homCount (D : Digraph V) (D' : Digraph W) [DecidableRel D.Adj] [DecidableRel D'.Adj] : ℕ :=
  Fintype.card (D →g D')

/--
The **homomorphism density** `t_D(D')` of a digraph `D` in a digraph `D'`.
It is defined as `#Hom(D, D') / |W|^{|V|}`.
-/
noncomputable def homDensity (D : Digraph V) (D' : Digraph W)
    [DecidableRel D.Adj] [DecidableRel D'.Adj] : ℝ :=
  (homCount D D' : ℝ) / (Fintype.card W : ℝ) ^ (Fintype.card V)

end Digraph

/-! ### Proof of `SidorenkoConjecture.tournament_anti_sidorenko_single_even_degree_tree` -/

namespace SidorenkoConjecture

section TreePaths

open scoped Classical

variable {V : Type*} {T : SimpleGraph V}

/-- The unique simple path in the tree `T` from root `r` to `v`. -/
private noncomputable def pathFrom (hTree : T.IsTree) (r v : V) : T.Walk r v :=
  (hTree.existsUnique_path r v).choose

private lemma pathFrom_isPath (hTree : T.IsTree) (r v : V) :
    (pathFrom hTree r v).IsPath :=
  (hTree.existsUnique_path r v).choose_spec.1

private lemma pathFrom_unique (hTree : T.IsTree) (r v : V)
    {p : T.Walk r v} (hp : p.IsPath) : p = pathFrom hTree r v :=
  (hTree.existsUnique_path r v).choose_spec.2 p hp

private lemma pathFrom_self (hTree : T.IsTree) (r : V) :
    pathFrom hTree r r = SimpleGraph.Walk.nil :=
  (pathFrom_unique hTree r r SimpleGraph.Walk.IsPath.nil).symm

/-- `c` is a child of `v` in `T` rooted at `r` if `T.Adj v c` and `v` lies on the path `r ↝ c`. -/
private def IsChild (hTree : T.IsTree) (r v c : V) : Prop :=
  T.Adj v c ∧ v ∈ (pathFrom hTree r c).support

private lemma isChild_asymm (hTree : T.IsTree) (r : V) {u v : V}
    (h : IsChild hTree r u v) : ¬ IsChild hTree r v u := by
  intro h'
  have hnot := hTree.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
    (pathFrom_isPath hTree r v) (pathFrom_isPath hTree r u) h.1.symm h.2
  exact hnot h'.2

private lemma adj_iff_isChild_or (hTree : T.IsTree) (r : V) {u v : V} :
    T.Adj u v ↔ IsChild hTree r u v ∨ IsChild hTree r v u := by
  constructor
  · intro hadj
    by_cases huv : u ∈ (pathFrom hTree r v).support
    · exact Or.inl ⟨hadj, huv⟩
    · refine Or.inr ⟨hadj.symm, ?_⟩
      exact hTree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (pathFrom_isPath hTree r u) (pathFrom_isPath hTree r v) hadj huv
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · exact h.symm

private lemma not_isChild_root (hTree : T.IsTree) (r v : V) :
    ¬ IsChild hTree r v r := by
  rintro ⟨hadj, hmem⟩
  rw [pathFrom_self, SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
  exact hadj.ne hmem

private lemma existsUnique_parent (hTree : T.IsTree) (r : V) {v : V} (hv : v ≠ r) :
    ∃! p : V, IsChild hTree r p v := by
  have hne : ¬ (pathFrom hTree r v).Nil := by
    intro hnil
    exact hv (SimpleGraph.Walk.Nil.eq hnil).symm
  refine ⟨(pathFrom hTree r v).penultimate, ?_, ?_⟩
  · refine ⟨SimpleGraph.Walk.adj_penultimate hne, ?_⟩
    exact SimpleGraph.Walk.getVert_mem_support (pathFrom hTree r v) _
  · intro p hp
    exact hTree.isAcyclic.eq_penultimate_of_adj_end (pathFrom_isPath hTree r v) hp.1.symm hp.2

private lemma takeUntil_pathFrom (hTree : T.IsTree) (r : V) {v u : V}
    (hv : v ∈ (pathFrom hTree r u).support) :
    (pathFrom hTree r u).takeUntil v hv = pathFrom hTree r v :=
  pathFrom_unique hTree r v ((pathFrom_isPath hTree r u).takeUntil hv)

end TreePaths

section FiniteTree

open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- The finset of children of `v` in `T` rooted at `r`. -/
private noncomputable def children (hTree : T.IsTree) (r v : V) : Finset V :=
  Finset.univ.filter (fun c => IsChild hTree r v c)

private lemma mem_children_iff (hTree : T.IsTree) (r v c : V) :
    c ∈ children hTree r v ↔ IsChild hTree r v c := by
  simp [children]

private lemma children_root_eq_neighborFinset [DecidableRel T.Adj] (hTree : T.IsTree) (r : V) :
    children hTree r r = T.neighborFinset r := by
  ext c
  rw [mem_children_iff, SimpleGraph.mem_neighborFinset]
  constructor
  · exact fun h => h.1
  · intro hadj
    rcases (adj_iff_isChild_or hTree r).mp hadj with h | h
    · exact h
    · exact absurd h (not_isChild_root hTree r c)

private lemma card_children_add_one_eq_degree [DecidableRel T.Adj]
    (hTree : T.IsTree) (r : V) {v : V} (hv : v ≠ r) :
    (children hTree r v).card + 1 = T.degree v := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_parent hTree r hv
  have hnotmem : p ∉ children hTree r v := by
    rw [mem_children_iff]
    exact isChild_asymm hTree r hp
  have heq : T.neighborFinset v = insert p (children hTree r v) := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, mem_children_iff]
    constructor
    · intro hadj
      rcases (adj_iff_isChild_or hTree r).mp hadj with h | h
      · exact Or.inr h
      · exact Or.inl (huniq u h)
    · rintro (rfl | h)
      · exact hp.1.symm
      · exact h.1
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_insert_of_notMem hnotmem]

private lemma even_card_children [DecidableRel T.Adj] (hTree : T.IsTree)
    (hEven : (Finset.univ.filter (fun v => Even (T.degree v))).card = 1)
    {r : V} (hr : Even (T.degree r)) (v : V) :
    Even (children hTree r v).card := by
  by_cases hv : v = r
  · subst hv
    rw [children_root_eq_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree]
    exact hr
  · have hnotEven : ¬ Even (T.degree v) := by
      intro hvEven
      have hrMem : r ∈ Finset.univ.filter (fun u => Even (T.degree u)) := by simp [hr]
      have hvMem : v ∈ Finset.univ.filter (fun u => Even (T.degree u)) := by simp [hvEven]
      have hsub : ({r, v} : Finset V) ⊆ Finset.univ.filter (fun u => Even (T.degree u)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hv), hEven] at hcard
      omega
    have hdeg := card_children_add_one_eq_degree hTree r hv
    rw [Nat.not_even_iff_odd] at hnotEven
    rcases hnotEven with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    omega

/-- Balanced split of `children hTree r v` into outward children (first half) and inward children (second half). -/
private noncomputable def outChildren (hTree : T.IsTree) (r v : V) : Finset V :=
  (children hTree r v).filter (fun c =>
    if hc : c ∈ children hTree r v then
      ((children hTree r v).equivFin ⟨c, hc⟩).val < (children hTree r v).card / 2
    else False)

private noncomputable def inChildren (hTree : T.IsTree) (r v : V) : Finset V :=
  (children hTree r v).filter (fun c =>
    if hc : c ∈ children hTree r v then
      (children hTree r v).card / 2 ≤ ((children hTree r v).equivFin ⟨c, hc⟩).val
    else False)

private lemma outChildren_subset (hTree : T.IsTree) (r v : V) :
    outChildren hTree r v ⊆ children hTree r v :=
  Finset.filter_subset _ _

private lemma inChildren_subset (hTree : T.IsTree) (r v : V) :
    inChildren hTree r v ⊆ children hTree r v :=
  Finset.filter_subset _ _

private lemma disjoint_outChildren_inChildren (hTree : T.IsTree) (r v : V) :
    Disjoint (outChildren hTree r v) (inChildren hTree r v) := by
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  simp only [outChildren, inChildren, Finset.mem_filter] at hc1 hc2
  rcases hc1 with ⟨hc, h1⟩
  rcases hc2 with ⟨_, h2⟩
  simp only [hc, ↓reduceDIte] at h1 h2
  omega

private lemma outChildren_union_inChildren (hTree : T.IsTree) (r v : V) :
    outChildren hTree r v ∪ inChildren hTree r v = children hTree r v := by
  ext c
  simp only [Finset.mem_union, outChildren, inChildren, Finset.mem_filter]
  constructor
  · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  · intro hc
    by_cases hlt : ((children hTree r v).equivFin ⟨c, hc⟩).val < (children hTree r v).card / 2
    · exact Or.inl ⟨hc, by simp [hc, hlt]⟩
    · exact Or.inr ⟨hc, by simp [hc]; omega⟩

private lemma card_outChildren (hTree : T.IsTree) (r v : V) :
    (outChildren hTree r v).card = (children hTree r v).card / 2 := by
  set S := children hTree r v
  set k := S.card / 2
  have hk : k ≤ S.card := Nat.div_le_self _ _
  have hbij : (outChildren hTree r v).card = (Finset.univ.filter (fun i : Fin S.card => i.val < k)).card := by
    refine Finset.card_bij (fun c hc => S.equivFin ⟨c, outChildren_subset hTree r v hc⟩) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [outChildren, Finset.mem_filter] at hc
      have h1 := hc.2
      simp only [hc.1, ↓reduceDIte] at h1
      exact h1
    · intro c₁ hc₁ c₂ hc₂ heq
      have := (S.equivFin).injective heq
      exact congrArg Subtype.val this
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let c := S.equivFin.symm i
      refine ⟨c.1, ?_, ?_⟩
      · simp only [outChildren, Finset.mem_filter]
        refine ⟨c.2, ?_⟩
        split_ifs with hc
        · have hval : (S.equivFin ⟨c.1, hc⟩) = i := by
            simp [c]
          simpa [S, k, hval] using hi
        · exact absurd c.2 hc
      · simp [c]
  rw [hbij]
  have hfin : (Finset.univ.filter (fun i : Fin S.card => i.val < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro n hn
      rw [Finset.mem_range] at hn
      refine ⟨⟨n, lt_of_lt_of_le hn hk⟩, ?_, rfl⟩
      simp [hn]
  rw [hfin, Finset.card_range]

private lemma card_inChildren_of_even (hTree : T.IsTree) (r v : V)
    (heven : Even (children hTree r v).card) :
    (inChildren hTree r v).card = (children hTree r v).card / 2 := by
  have hunion := outChildren_union_inChildren hTree r v
  have hdisj := disjoint_outChildren_inChildren hTree r v
  have hsum : (outChildren hTree r v).card + (inChildren hTree r v).card = (children hTree r v).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hout := card_outChildren hTree r v
  rcases heven with ⟨k, hk⟩
  omega

/-- Balanced orientation `D` of the tree `T` rooted at `r`. -/
private noncomputable def balancedDigraph (hTree : T.IsTree) (r : V) : Digraph V where
  Adj u v := v ∈ outChildren hTree r u ∨ u ∈ inChildren hTree r v

private lemma balancedDigraph_isOrientation (hTree : T.IsTree) (r : V) :
    (balancedDigraph hTree r).IsOrientation T := by
  refine ⟨?_, ?_⟩
  · intro u v hadj
    rcases hadj with h | h
    · exact ((mem_children_iff hTree r u v).mp (outChildren_subset hTree r u h)).1
    · exact ((mem_children_iff hTree r v u).mp (inChildren_subset hTree r v h)).1.symm
  · intro u v hadj
    rcases (adj_iff_isChild_or hTree r).mp hadj with huv | hvu
    · have hnot : ¬ IsChild hTree r v u := isChild_asymm hTree r huv
      have hu_not_out : u ∉ outChildren hTree r v := fun h =>
        hnot ((mem_children_iff hTree r v u).mp (outChildren_subset hTree r v h))
      have hu_not_in : u ∉ inChildren hTree r v := fun h =>
        hnot ((mem_children_iff hTree r v u).mp (inChildren_subset hTree r v h))
      have hv_mem : v ∈ children hTree r u := (mem_children_iff hTree r u v).mpr huv
      rw [← outChildren_union_inChildren hTree r u, Finset.mem_union] at hv_mem
      have hdisj := Finset.disjoint_left.mp (disjoint_outChildren_inChildren hTree r u)
      simp only [balancedDigraph, hu_not_out, hu_not_in, or_false, false_or]
      constructor
      · intro hv_out hv_in
        exact hdisj hv_out hv_in
      · intro hv_not_in
        rcases hv_mem with hv_out | hv_in
        · exact hv_out
        · exact absurd hv_in hv_not_in
    · have hnot : ¬ IsChild hTree r u v := isChild_asymm hTree r hvu
      have hv_not_out : v ∉ outChildren hTree r u := fun h =>
        hnot ((mem_children_iff hTree r u v).mp (outChildren_subset hTree r u h))
      have hv_not_in : v ∉ inChildren hTree r u := fun h =>
        hnot ((mem_children_iff hTree r u v).mp (inChildren_subset hTree r u h))
      have hu_mem : u ∈ children hTree r v := (mem_children_iff hTree r v u).mpr hvu
      rw [← outChildren_union_inChildren hTree r v, Finset.mem_union] at hu_mem
      have hdisj := Finset.disjoint_left.mp (disjoint_outChildren_inChildren hTree r v)
      simp only [balancedDigraph, hv_not_out, hv_not_in, or_false, false_or]
      constructor
      · intro hu_in hu_out
        exact hdisj hu_out hu_in
      · intro hu_not_out
        rcases hu_mem with hu_out | hu_in
        · exact absurd hu_out hu_not_out
        · exact hu_in

/-- The rooted subtree of descendants of `v` (including `v` itself). -/
private noncomputable def subtree (hTree : T.IsTree) (r v : V) : Finset V :=
  Finset.univ.filter (fun u => v ∈ (pathFrom hTree r u).support)

private lemma mem_subtree_iff (hTree : T.IsTree) (r v u : V) :
    u ∈ subtree hTree r v ↔ v ∈ (pathFrom hTree r u).support := by
  simp [subtree]

private lemma mem_subtree_self (hTree : T.IsTree) (r v : V) :
    v ∈ subtree hTree r v := by
  rw [mem_subtree_iff]
  exact SimpleGraph.Walk.end_mem_support _

private lemma subtree_root_eq_univ (hTree : T.IsTree) (r : V) :
    subtree hTree r r = Finset.univ := by
  ext u
  simp [mem_subtree_iff, SimpleGraph.Walk.start_mem_support]

private lemma subtree_subset_of_mem_subtree (hTree : T.IsTree) (r : V) {v w u : V}
    (hw : w ∈ subtree hTree r v) (hu : u ∈ subtree hTree r w) :
    u ∈ subtree hTree r v := by
  rw [mem_subtree_iff] at hw hu ⊢
  have htake := takeUntil_pathFrom hTree r hu
  rw [← htake] at hw
  exact SimpleGraph.Walk.support_takeUntil_subset_support _ hu hw

private lemma subtree_subset_of_isChild (hTree : T.IsTree) (r : V) {v c : V}
    (hc : IsChild hTree r v c) :
    subtree hTree r c ⊆ subtree hTree r v := by
  intro u hu
  exact subtree_subset_of_mem_subtree hTree r ((mem_subtree_iff hTree r v c).mpr hc.2) hu

private lemma not_mem_subtree_of_isChild (hTree : T.IsTree) (r : V) {v c : V}
    (hc : IsChild hTree r v c) :
    v ∉ subtree hTree r c := by
  rw [mem_subtree_iff]
  exact hTree.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
    (pathFrom_isPath hTree r c) (pathFrom_isPath hTree r v) hc.1.symm hc.2

private lemma eq_snd_dropUntil_of_mem_subtree_child (hTree : T.IsTree) (r : V) {v c u : V}
    (hc : IsChild hTree r v c) (hu : u ∈ subtree hTree r c) :
    ∃ hv : v ∈ (pathFrom hTree r u).support,
      c = ((pathFrom hTree r u).dropUntil v hv).snd := by
  have hv : v ∈ (pathFrom hTree r u).support :=
    (mem_subtree_iff hTree r v u).mp (subtree_subset_of_isChild hTree r hc hu)
  refine ⟨hv, ?_⟩
  have hcu : c ∈ (pathFrom hTree r u).support := (mem_subtree_iff hTree r c u).mp hu
  have hspec := SimpleGraph.Walk.take_spec (pathFrom hTree r u) hv
  have hsupp : (pathFrom hTree r u).support =
      ((pathFrom hTree r u).takeUntil v hv).support ++
        ((pathFrom hTree r u).dropUntil v hv).support.tail := by
    conv_lhs => rw [← hspec]
    exact SimpleGraph.Walk.support_append _ _
  have hc_not_take : c ∉ ((pathFrom hTree r u).takeUntil v hv).support := by
    rw [takeUntil_pathFrom hTree r hv]
    exact (mem_subtree_iff hTree r c v).not.mp (not_mem_subtree_of_isChild hTree r hc)
  have hc_drop : c ∈ ((pathFrom hTree r u).dropUntil v hv).support := by
    rw [hsupp, List.mem_append] at hcu
    rcases hcu with h1 | h2
    · exact absurd h1 hc_not_take
    · exact List.mem_of_mem_tail h2
  exact hTree.isAcyclic.eq_snd_of_adj_start
    ((pathFrom_isPath hTree r u).dropUntil hv) hc.1 hc_drop

private lemma pairwiseDisjoint_subtree_children (hTree : T.IsTree) (r v : V) :
    (children hTree r v : Set V).PairwiseDisjoint (subtree hTree r) := by
  intro c₁ hc₁ c₂ hc₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨hv, h1⟩ := eq_snd_dropUntil_of_mem_subtree_child hTree r
    ((mem_children_iff hTree r v c₁).mp hc₁) hu₁
  obtain ⟨_, h2⟩ := eq_snd_dropUntil_of_mem_subtree_child hTree r
    ((mem_children_iff hTree r v c₂).mp hc₂) hu₂
  exact hne (h1.trans h2.symm)

private lemma existsUnique_child_of_mem_subtree_ne (hTree : T.IsTree) (r : V) {v u : V}
    (hu : u ∈ subtree hTree r v) (hne : u ≠ v) :
    ∃! c : V, c ∈ children hTree r v ∧ u ∈ subtree hTree r c := by
  have hv : v ∈ (pathFrom hTree r u).support := (mem_subtree_iff hTree r v u).mp hu
  set q := (pathFrom hTree r u).dropUntil v hv
  have hq_not_nil : ¬ q.Nil := by
    intro hnil
    exact hne (SimpleGraph.Walk.Nil.eq hnil).symm
  let c := q.snd
  have hadj : T.Adj v c := SimpleGraph.Walk.adj_snd hq_not_nil
  have hc_mem_q : c ∈ q.support := by
    change q.getVert 1 ∈ q.support
    exact SimpleGraph.Walk.getVert_mem_support q 1
  have hc_mem_u : c ∈ (pathFrom hTree r u).support :=
    SimpleGraph.Walk.support_dropUntil_subset_support _ hv hc_mem_q
  have hc_not_v : c ∉ (pathFrom hTree r v).support := by
    intro hcv
    rw [← takeUntil_pathFrom hTree r hv] at hcv
    have hspec := SimpleGraph.Walk.take_spec (pathFrom hTree r u) hv
    have hp := pathFrom_isPath hTree r u
    rw [← hspec] at hp
    have hc_tail : c ∈ q.support.tail := by
      cases hq : q with
      | nil => exact absurd (hq ▸ SimpleGraph.Walk.Nil.nil) hq_not_nil
      | cons h _ =>
        simp [c, hq]
    have hnodup := hp.support_nodup
    rw [SimpleGraph.Walk.support_append, List.nodup_append] at hnodup
    exact hnodup.2.2 c hcv c hc_tail rfl
  have hc_child : IsChild hTree r v c := by
    refine ⟨hadj, ?_⟩
    exact hTree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (pathFrom_isPath hTree r c) (pathFrom_isPath hTree r v) hadj.symm hc_not_v
  refine ⟨c, ⟨(mem_children_iff hTree r v c).mpr hc_child, (mem_subtree_iff hTree r c u).mpr hc_mem_u⟩, ?_⟩
  intro c' ⟨hc'_ch, hu'⟩
  obtain ⟨_, heq⟩ := eq_snd_dropUntil_of_mem_subtree_child hTree r
    ((mem_children_iff hTree r v c').mp hc'_ch) hu'
  exact heq

private lemma subtree_eq_insert_biUnion (hTree : T.IsTree) (r v : V) :
    subtree hTree r v = insert v ((children hTree r v).biUnion (subtree hTree r)) := by
  ext u
  rw [Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro hu
    by_cases hne : u = v
    · exact Or.inl hne
    · obtain ⟨c, ⟨hc, huc⟩, _⟩ := existsUnique_child_of_mem_subtree_ne hTree r hu hne
      exact Or.inr ⟨c, hc, huc⟩
  · rintro (h | ⟨c, hc, huc⟩)
    · rw [h]
      exact mem_subtree_self hTree r v
    · exact subtree_subset_of_isChild hTree r ((mem_children_iff hTree r v c).mp hc) huc

private lemma card_subtree_eq (hTree : T.IsTree) (r v : V) :
    (subtree hTree r v).card = 1 + ∑ c ∈ children hTree r v, (subtree hTree r c).card := by
  have hv_not : v ∉ (children hTree r v).biUnion (subtree hTree r) := by
    rw [Finset.mem_biUnion]
    rintro ⟨c, hc, hvc⟩
    exact not_mem_subtree_of_isChild hTree r ((mem_children_iff hTree r v c).mp hc) hvc
  rw [subtree_eq_insert_biUnion hTree r v, Finset.card_insert_of_notMem hv_not,
    Finset.card_biUnion (pairwiseDisjoint_subtree_children hTree r v), add_comm]

private lemma card_subtree_lt_of_mem_children (hTree : T.IsTree) (r : V) {v c : V}
    (hc : c ∈ children hTree r v) :
    (subtree hTree r c).card < (subtree hTree r v).card := by
  rw [card_subtree_eq hTree r v]
  have hle : (subtree hTree r c).card ≤ ∑ c' ∈ children hTree r v, (subtree hTree r c').card :=
    Finset.single_le_sum (f := fun c' => (subtree hTree r c').card) (fun _ _ => Nat.zero_le _) hc
  omega

private lemma card_subtree_pos (hTree : T.IsTree) (r v : V) :
    0 < (subtree hTree r v).card :=
  Finset.card_pos.mpr ⟨v, mem_subtree_self hTree r v⟩

private lemma child_same_subtree_of_adj (hTree : T.IsTree) (r : V) {c x y : V}
    (hx : x ∈ subtree hTree r c) (hxy : IsChild hTree r x y) :
    y ∈ subtree hTree r c :=
  subtree_subset_of_mem_subtree hTree r hx ((mem_subtree_iff hTree r x y).mpr hxy.2)

/-! ### Subtree homomorphism counting and inductive bound -/

/-- Rooted digraph homomorphisms from the induced subdigraph on `subtree hTree r v` to `G`
sending `v` to `w`. -/
private def SubHom {W : Type*} (hTree : T.IsTree) (r : V) (G : Digraph W) (v : V) (w : W) :=
  { f : subtree hTree r v → W //
      f ⟨v, mem_subtree_self hTree r v⟩ = w ∧
      ∀ (x y : subtree hTree r v),
        (balancedDigraph hTree r).Adj x.1 y.1 → G.Adj (f x) (f y) }

private noncomputable instance {W : Type*} [Fintype W]
    (hTree : T.IsTree) (r : V) (G : Digraph W) (v : V) (w : W) :
    Fintype (SubHom hTree r G v w) :=
  Subtype.fintype _

private def outNbr {W : Type*} [Fintype W] (G : Digraph W) [DecidableRel G.Adj] (w : W) : Finset W :=
  Finset.univ.filter (fun u => G.Adj w u)

private def inNbr {W : Type*} [Fintype W] (G : Digraph W) [DecidableRel G.Adj] (w : W) : Finset W :=
  Finset.univ.filter (fun u => G.Adj u w)

private lemma four_mul_outNbr_mul_inNbr_le {W : Type*} [Fintype W]
    (G : Digraph W) [DecidableRel G.Adj] (hTourn : G.IsTournament) (w : W) :
    4 * (outNbr G w).card * (inNbr G w).card ≤ (Fintype.card W) ^ 2 := by
  have hdisj : Disjoint (outNbr G w) (inNbr G w) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [outNbr, inNbr, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    by_cases hwu : w = u
    · subst hwu
      exact hTourn.1 w hu1
    · exact ((hTourn.2 w u hwu).mp hu1) hu2
  have hsum : (outNbr G w).card + (inNbr G w).card ≤ Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have h1 : 4 * ((outNbr G w).card : ℤ) * (inNbr G w).card ≤
      ((outNbr G w).card + (inNbr G w).card : ℤ) ^ 2 := by
    nlinarith only [sq_nonneg (((outNbr G w).card : ℤ) - (inNbr G w).card)]
  have h2 : ((outNbr G w).card + (inNbr G w).card : ℤ) ^ 2 ≤ (Fintype.card W : ℤ) ^ 2 := by
    have hsumZ : ((outNbr G w).card + (inNbr G w).card : ℤ) ≤ (Fintype.card W : ℤ) := by
      exact_mod_cast hsum
    have hnn : (0 : ℤ) ≤ ((outNbr G w).card + (inNbr G w).card : ℤ) := by positivity
    nlinarith only [hsumZ, hnn]
  have h3 : (4 * (outNbr G w).card * (inNbr G w).card : ℤ) ≤ (Fintype.card W ^ 2 : ℤ) := by
    linarith only [h1, h2]
  exact_mod_cast h3

/-- Allowed target vertices for a child `c` of `v` given the image `w` of `v`. -/
private noncomputable def allowedTargets {W : Type*} [Fintype W] (hTree : T.IsTree) (r : V)
    (G : Digraph W) [DecidableRel G.Adj] (v c : V) (w : W) : Finset W :=
  if c ∈ outChildren hTree r v then outNbr G w else inNbr G w

private lemma mem_allowedTargets_iff {W : Type*} [Fintype W] (hTree : T.IsTree) (r : V)
    (G : Digraph W) [DecidableRel G.Adj] {v c : V} (hc : c ∈ children hTree r v) (w u : W) :
    u ∈ allowedTargets hTree r G v c w ↔
      ((balancedDigraph hTree r).Adj v c → G.Adj w u) ∧
      ((balancedDigraph hTree r).Adj c v → G.Adj u w) := by
  have hvc : IsChild hTree r v c := (mem_children_iff hTree r v c).mp hc
  have hnot : ¬ IsChild hTree r c v := isChild_asymm hTree r hvc
  have hv_not_out : v ∉ outChildren hTree r c := fun h =>
    hnot ((mem_children_iff hTree r c v).mp (outChildren_subset hTree r c h))
  have hv_not_in : v ∉ inChildren hTree r c := fun h =>
    hnot ((mem_children_iff hTree r c v).mp (inChildren_subset hTree r c h))
  have hdisj := Finset.disjoint_left.mp (disjoint_outChildren_inChildren hTree r v)
  have hunion : c ∈ outChildren hTree r v ∨ c ∈ inChildren hTree r v := by
    rw [← Finset.mem_union, outChildren_union_inChildren]
    exact hc
  by_cases hout : c ∈ outChildren hTree r v
  · have hnotin : c ∉ inChildren hTree r v := hdisj hout
    simp [allowedTargets, hout, outNbr, balancedDigraph, hv_not_out, hv_not_in, hnotin]
  · have hin : c ∈ inChildren hTree r v := hunion.resolve_left hout
    simp [allowedTargets, hout, inNbr, balancedDigraph, hv_not_out, hv_not_in, hin]

/-- Glue child subtree homomorphisms into a map on `subtree hTree r v`. -/
private noncomputable def glueSubHomFun {W : Type*} [Fintype W]
    (hTree : T.IsTree) (r : V) (G : Digraph W) [DecidableRel G.Adj] (v : V) (w : W)
    (g : ∀ c : children hTree r v,
      Σ u : allowedTargets hTree r G v c.1 w, SubHom hTree r G c.1 u.1)
    (x : subtree hTree r v) : W :=
  if hxv : x.1 = v then w
  else
    let hex := existsUnique_child_of_mem_subtree_ne hTree r x.2 hxv
    (g ⟨hex.choose, hex.choose_spec.1.1⟩).2.1 ⟨x.1, hex.choose_spec.1.2⟩

private lemma glueSubHomFun_root {W : Type*} [Fintype W]
    (hTree : T.IsTree) (r : V) (G : Digraph W) [DecidableRel G.Adj] (v : V) (w : W)
    (g : ∀ c : children hTree r v,
      Σ u : allowedTargets hTree r G v c.1 w, SubHom hTree r G c.1 u.1) :
    glueSubHomFun hTree r G v w g ⟨v, mem_subtree_self hTree r v⟩ = w := by
  simp [glueSubHomFun]

private lemma glueSubHomFun_child {W : Type*} [Fintype W]
    (hTree : T.IsTree) (r : V) (G : Digraph W) [DecidableRel G.Adj] (v : V) (w : W)
    (g : ∀ c : children hTree r v,
      Σ u : allowedTargets hTree r G v c.1 w, SubHom hTree r G c.1 u.1)
    (c : children hTree r v) (x : subtree hTree r c.1) :
    glueSubHomFun hTree r G v w g
        ⟨x.1, subtree_subset_of_isChild hTree r ((mem_children_iff hTree r v c.1).mp c.2) x.2⟩ =
      (g c).2.1 x := by
  have hxv : x.1 ≠ v := by
    intro h
    have hv_in : v ∈ subtree hTree r c.1 := by
      have hx2 := x.2
      rwa [h] at hx2
    exact not_mem_subtree_of_isChild hTree r ((mem_children_iff hTree r v c.1).mp c.2) hv_in
  simp only [glueSubHomFun, hxv, ↓reduceDIte]
  have hcong : ∀ (c₁ c₂ : children hTree r v) (heq : c₁ = c₂)
      (hx₁ : x.1 ∈ subtree hTree r c₁.1) (hx₂ : x.1 ∈ subtree hTree r c₂.1),
      (g c₁).2.1 ⟨x.1, hx₁⟩ = (g c₂).2.1 ⟨x.1, hx₂⟩ := by
    rintro c₁ _ rfl hx₁ hx₂
    rfl
  let hex := existsUnique_child_of_mem_subtree_ne hTree r
    (subtree_subset_of_isChild hTree r ((mem_children_iff hTree r v c.1).mp c.2) x.2) hxv
  have heq_sub : (⟨hex.choose, hex.choose_spec.1.1⟩ : children hTree r v) = c :=
    Subtype.ext (hex.choose_spec.2 c.1 ⟨c.2, x.2⟩).symm
  exact hcong ⟨hex.choose, hex.choose_spec.1.1⟩ c heq_sub hex.choose_spec.1.2 x.2

/-- Decomposition equivalence for rooted subtree homomorphisms. -/
private noncomputable def subHomEquiv {W : Type*} [Fintype W]
    (hTree : T.IsTree) (r : V) (G : Digraph W) [DecidableRel G.Adj] (v : V) (w : W) :
    SubHom hTree r G v w ≃
      ∀ c : children hTree r v,
        Σ u : allowedTargets hTree r G v c.1 w, SubHom hTree r G c.1 u.1 where
  toFun f c :=
    let hc : IsChild hTree r v c.1 := (mem_children_iff hTree r v c.1).mp c.2
    let hsub : subtree hTree r c.1 ⊆ subtree hTree r v := subtree_subset_of_isChild hTree r hc
    let hc_in_v : c.1 ∈ subtree hTree r v := hsub (mem_subtree_self hTree r c.1)
    let u : W := f.1 ⟨c.1, hc_in_v⟩
    have hu : u ∈ allowedTargets hTree r G v c.1 w := by
      rw [mem_allowedTargets_iff hTree r G c.2 w u]
      refine ⟨fun hadj => ?_, fun hadj => ?_⟩
      · have := f.2.2 ⟨v, mem_subtree_self hTree r v⟩ ⟨c.1, hc_in_v⟩ hadj
        rwa [f.2.1] at this
      · have := f.2.2 ⟨c.1, hc_in_v⟩ ⟨v, mem_subtree_self hTree r v⟩ hadj
        rwa [f.2.1] at this
    ⟨⟨u, hu⟩, ⟨fun x => f.1 ⟨x.1, hsub x.2⟩, rfl,
      fun x y hadj => f.2.2 ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ hadj⟩⟩
  invFun g :=
    ⟨glueSubHomFun hTree r G v w g, glueSubHomFun_root hTree r G v w g, by
      intro x y hadj
      have hTadj : T.Adj x.1 y.1 := (balancedDigraph_isOrientation hTree r).1 x.1 y.1 hadj
      rcases (adj_iff_isChild_or hTree r).mp hTadj with hxy | hyx
      · by_cases hxv : x.1 = v
        · have hx_val : glueSubHomFun hTree r G v w g x = w := by
            have hx_eq : x = ⟨v, mem_subtree_self hTree r v⟩ := Subtype.ext hxv
            rw [hx_eq, glueSubHomFun_root]
          have hvy : IsChild hTree r v y.1 := by simpa [hxv] using hxy
          have hy_ch : y.1 ∈ children hTree r v := (mem_children_iff hTree r v y.1).mpr hvy
          have hy_val : glueSubHomFun hTree r G v w g y = (g ⟨y.1, hy_ch⟩).1.1 := by
            have h1 := glueSubHomFun_child hTree r G v w g ⟨y.1, hy_ch⟩ ⟨y.1, mem_subtree_self hTree r y.1⟩
            simpa [(g ⟨y.1, hy_ch⟩).2.2.1] using h1
          rw [hx_val, hy_val]
          have hmem := (mem_allowedTargets_iff hTree r G hy_ch w (g ⟨y.1, hy_ch⟩).1.1).mp
            (g ⟨y.1, hy_ch⟩).1.2
          have hadj' : (balancedDigraph hTree r).Adj v y.1 := by simpa [hxv] using hadj
          exact hmem.1 hadj'
        · obtain ⟨c, ⟨hc, hxc⟩, _⟩ := existsUnique_child_of_mem_subtree_ne hTree r x.2 hxv
          have hyc : y.1 ∈ subtree hTree r c := child_same_subtree_of_adj hTree r hxc hxy
          have hx_val : glueSubHomFun hTree r G v w g x = (g ⟨c, hc⟩).2.1 ⟨x.1, hxc⟩ :=
            glueSubHomFun_child hTree r G v w g ⟨c, hc⟩ ⟨x.1, hxc⟩
          have hy_val : glueSubHomFun hTree r G v w g y = (g ⟨c, hc⟩).2.1 ⟨y.1, hyc⟩ :=
            glueSubHomFun_child hTree r G v w g ⟨c, hc⟩ ⟨y.1, hyc⟩
          rw [hx_val, hy_val]
          exact (g ⟨c, hc⟩).2.2.2 ⟨x.1, hxc⟩ ⟨y.1, hyc⟩ hadj
      · by_cases hyv : y.1 = v
        · have hy_val : glueSubHomFun hTree r G v w g y = w := by
            have hy_eq : y = ⟨v, mem_subtree_self hTree r v⟩ := Subtype.ext hyv
            rw [hy_eq, glueSubHomFun_root]
          have hvx : IsChild hTree r v x.1 := by simpa [hyv] using hyx
          have hx_ch : x.1 ∈ children hTree r v := (mem_children_iff hTree r v x.1).mpr hvx
          have hx_val : glueSubHomFun hTree r G v w g x = (g ⟨x.1, hx_ch⟩).1.1 := by
            have h1 := glueSubHomFun_child hTree r G v w g ⟨x.1, hx_ch⟩ ⟨x.1, mem_subtree_self hTree r x.1⟩
            simpa [(g ⟨x.1, hx_ch⟩).2.2.1] using h1
          rw [hx_val, hy_val]
          have hmem := (mem_allowedTargets_iff hTree r G hx_ch w (g ⟨x.1, hx_ch⟩).1.1).mp
            (g ⟨x.1, hx_ch⟩).1.2
          have hadj' : (balancedDigraph hTree r).Adj x.1 v := by simpa [hyv] using hadj
          exact hmem.2 hadj'
        · obtain ⟨c, ⟨hc, hyc⟩, _⟩ := existsUnique_child_of_mem_subtree_ne hTree r y.2 hyv
          have hxc : x.1 ∈ subtree hTree r c := child_same_subtree_of_adj hTree r hyc hyx
          have hx_val : glueSubHomFun hTree r G v w g x = (g ⟨c, hc⟩).2.1 ⟨x.1, hxc⟩ :=
            glueSubHomFun_child hTree r G v w g ⟨c, hc⟩ ⟨x.1, hxc⟩
          have hy_val : glueSubHomFun hTree r G v w g y = (g ⟨c, hc⟩).2.1 ⟨y.1, hyc⟩ :=
            glueSubHomFun_child hTree r G v w g ⟨c, hc⟩ ⟨y.1, hyc⟩
          rw [hx_val, hy_val]
          exact (g ⟨c, hc⟩).2.2.2 ⟨x.1, hxc⟩ ⟨y.1, hyc⟩ hadj⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    dsimp only
    by_cases hxv : x.1 = v
    · have hx_eq : x = ⟨v, mem_subtree_self hTree r v⟩ := Subtype.ext hxv
      rw [hx_eq, glueSubHomFun_root, f.2.1]
    · simp only [glueSubHomFun, hxv, ↓reduceDIte]
  right_inv g := by
    funext c
    have hval : ∀ (x : subtree hTree r c.1),
        glueSubHomFun hTree r G v w g
          ⟨x.1, subtree_subset_of_isChild hTree r ((mem_children_iff hTree r v c.1).mp c.2) x.2⟩ =
          (g c).2.1 x :=
      fun x => glueSubHomFun_child hTree r G v w g c x
    dsimp only
    cases hgc : g c with
    | mk u₀ f₀ =>
      refine Sigma.ext ?_ ?_
      · exact Subtype.ext (by dsimp only; rw [hval ⟨c.1, mem_subtree_self hTree r c.1⟩, hgc]; exact f₀.2.1)
      · have hheq : ∀ (u₁ u₂ : allowedTargets hTree r G v c.1 w) (hu : u₁ = u₂)
            (f₁ : SubHom hTree r G c.1 u₁.1) (f₂ : SubHom hTree r G c.1 u₂.1),
            (∀ x, f₁.1 x = f₂.1 x) → HEq f₁ f₂ := by
          rintro u₁ _ rfl f₁ f₂ hfx
          exact heq_of_eq (Subtype.ext (funext hfx))
        exact hheq _ u₀ (Subtype.ext (by dsimp only; rw [hval ⟨c.1, mem_subtree_self hTree r c.1⟩, hgc]; exact f₀.2.1)) _ f₀ (fun x => by
          dsimp only
          rw [hval x, hgc])

private lemma card_subHom_eq {W : Type*} [Fintype W]
    (hTree : T.IsTree) (r : V) (G : Digraph W) [DecidableRel G.Adj] (v : V) (w : W) :
    Fintype.card (SubHom hTree r G v w) =
      ∏ c ∈ children hTree r v,
        ∑ u ∈ allowedTargets hTree r G v c w, Fintype.card (SubHom hTree r G c u) := by
  rw [Fintype.card_congr (subHomEquiv hTree r G v w), Fintype.card_pi]
  rw [← Finset.prod_attach (children hTree r v)]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Fintype.card_sigma, ← Finset.sum_attach (allowedTargets hTree r G v c.1 w)]
  rfl

/-- Core inductive bound in `ℕ`: for every vertex `v` and every `w : W`,
`#SubHom(v, w) * 2 ^ (|subtree v| - 1) ≤ |W| ^ (|subtree v| - 1)`. -/
private lemma card_subHom_bound [DecidableRel T.Adj] {W : Type*} [Fintype W]
    (hTree : T.IsTree)
    (hEven : (Finset.univ.filter (fun v => Even (T.degree v))).card = 1)
    {r : V} (hr : Even (T.degree r))
    (G : Digraph W) [DecidableRel G.Adj] (hTourn : G.IsTournament) :
    ∀ (v : V) (w : W),
      Fintype.card (SubHom hTree r G v w) * 2 ^ ((subtree hTree r v).card - 1) ≤
        (Fintype.card W) ^ ((subtree hTree r v).card - 1) := by
  intro v
  induction hn : (subtree hTree r v).card using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    subst hn
    intro w
    set N := Fintype.card W
    have heven_ch : Even (children hTree r v).card := even_card_children hTree hEven hr v
    set k := (children hTree r v).card / 2
    have hch_card : (children hTree r v).card = 2 * k := by
      rcases heven_ch with ⟨m, hm⟩
      omega
    have hout_card : (outChildren hTree r v).card = k := card_outChildren hTree r v
    have hin_card : (inChildren hTree r v).card = k := card_inChildren_of_even hTree r v heven_ch
    have hchild_ih : ∀ c ∈ children hTree r v, ∀ u : W,
        Fintype.card (SubHom hTree r G c u) * 2 ^ ((subtree hTree r c).card - 1) ≤
          N ^ ((subtree hTree r c).card - 1) := by
      intro c hc u
      have hlt : (subtree hTree r c).card < (subtree hTree r v).card :=
        card_subtree_lt_of_mem_children hTree r hc
      exact ih (subtree hTree r c).card hlt c rfl u
    have hsum_le : ∀ c ∈ children hTree r v,
        (∑ u ∈ allowedTargets hTree r G v c w, Fintype.card (SubHom hTree r G c u)) *
            2 ^ ((subtree hTree r c).card - 1) ≤
          (allowedTargets hTree r G v c w).card * N ^ ((subtree hTree r c).card - 1) := by
      intro c hc
      rw [Finset.sum_mul]
      calc
        ∑ u ∈ allowedTargets hTree r G v c w,
            Fintype.card (SubHom hTree r G c u) * 2 ^ ((subtree hTree r c).card - 1)
          ≤ ∑ _u ∈ allowedTargets hTree r G v c w, N ^ ((subtree hTree r c).card - 1) :=
            Finset.sum_le_sum fun u _ => hchild_ih c hc u
        _ = (allowedTargets hTree r G v c w).card * N ^ ((subtree hTree r c).card - 1) := by
            simp
    have hprod_le :
        (∏ c ∈ children hTree r v,
            ∑ u ∈ allowedTargets hTree r G v c w, Fintype.card (SubHom hTree r G c u)) *
          (∏ c ∈ children hTree r v, 2 ^ ((subtree hTree r c).card - 1)) ≤
        (∏ c ∈ children hTree r v, (allowedTargets hTree r G v c w).card) *
          (∏ c ∈ children hTree r v, N ^ ((subtree hTree r c).card - 1)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun c hc => hsum_le c hc
    have hdeg_prod :
        (∏ c ∈ children hTree r v, (allowedTargets hTree r G v c w).card) =
          (outNbr G w).card ^ k * (inNbr G w).card ^ k := by
      rw [← outChildren_union_inChildren hTree r v,
        Finset.prod_union (disjoint_outChildren_inChildren hTree r v)]
      have h1 : ∏ c ∈ outChildren hTree r v, (allowedTargets hTree r G v c w).card =
          (outNbr G w).card ^ k := by
        calc
          ∏ c ∈ outChildren hTree r v, (allowedTargets hTree r G v c w).card
            = ∏ _c ∈ outChildren hTree r v, (outNbr G w).card := by
                refine Finset.prod_congr rfl fun c hc => ?_
                simp [allowedTargets, hc]
          _ = (outNbr G w).card ^ (outChildren hTree r v).card := Finset.prod_const _
          _ = (outNbr G w).card ^ k := by rw [hout_card]
      have h2 : ∏ c ∈ inChildren hTree r v, (allowedTargets hTree r G v c w).card =
          (inNbr G w).card ^ k := by
        calc
          ∏ c ∈ inChildren hTree r v, (allowedTargets hTree r G v c w).card
            = ∏ _c ∈ inChildren hTree r v, (inNbr G w).card := by
                refine Finset.prod_congr rfl fun c hc => ?_
                have hnot : c ∉ outChildren hTree r v :=
                  Finset.disjoint_right.mp (disjoint_outChildren_inChildren hTree r v) hc
                simp [allowedTargets, hnot]
          _ = (inNbr G w).card ^ (inChildren hTree r v).card := Finset.prod_const _
          _ = (inNbr G w).card ^ k := by rw [hin_card]
      rw [h1, h2]
    have hexp :
        2 * k + ∑ c ∈ children hTree r v, ((subtree hTree r c).card - 1) =
          (subtree hTree r v).card - 1 := by
      have hsum_add :
          (∑ c ∈ children hTree r v, ((subtree hTree r c).card - 1)) + (children hTree r v).card =
            ∑ c ∈ children hTree r v, (subtree hTree r c).card := by
        calc
          (∑ c ∈ children hTree r v, ((subtree hTree r c).card - 1)) + (children hTree r v).card
            = ∑ c ∈ children hTree r v, ((subtree hTree r c).card - 1 + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ c ∈ children hTree r v, (subtree hTree r c).card := by
                refine Finset.sum_congr rfl fun c _ => ?_
                exact Nat.sub_add_cancel (card_subtree_pos hTree r c)
      have hcard_v := card_subtree_eq hTree r v
      omega
    have hpow2 :
        2 ^ (2 * k) * (∏ c ∈ children hTree r v, 2 ^ ((subtree hTree r c).card - 1)) =
          2 ^ ((subtree hTree r v).card - 1) := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, hexp]
    have hpowN :
        N ^ (2 * k) * (∏ c ∈ children hTree r v, N ^ ((subtree hTree r c).card - 1)) =
          N ^ ((subtree hTree r v).card - 1) := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, hexp]
    have h4k :
        2 ^ (2 * k) * ((outNbr G w).card ^ k * (inNbr G w).card ^ k) ≤ N ^ (2 * k) := by
      have hbase : 4 * (outNbr G w).card * (inNbr G w).card ≤ N ^ 2 :=
        four_mul_outNbr_mul_inNbr_le G hTourn w
      calc
        2 ^ (2 * k) * ((outNbr G w).card ^ k * (inNbr G w).card ^ k)
          = (4 * (outNbr G w).card * (inNbr G w).card) ^ k := by
              rw [pow_mul, mul_pow, mul_pow]
              ring
        _ ≤ (N ^ 2) ^ k := Nat.pow_le_pow_left hbase k
        _ = N ^ (2 * k) := by rw [← pow_mul]
    rw [card_subHom_eq hTree r G v w]
    calc
      (∏ c ∈ children hTree r v,
          ∑ u ∈ allowedTargets hTree r G v c w, Fintype.card (SubHom hTree r G c u)) *
        2 ^ ((subtree hTree r v).card - 1)
        = 2 ^ (2 * k) *
            ((∏ c ∈ children hTree r v,
                ∑ u ∈ allowedTargets hTree r G v c w, Fintype.card (SubHom hTree r G c u)) *
              (∏ c ∈ children hTree r v, 2 ^ ((subtree hTree r c).card - 1))) := by
            rw [← hpow2]; ring
      _ ≤ 2 ^ (2 * k) *
            ((∏ c ∈ children hTree r v, (allowedTargets hTree r G v c w).card) *
              (∏ c ∈ children hTree r v, N ^ ((subtree hTree r c).card - 1))) :=
            Nat.mul_le_mul_left _ hprod_le
      _ = (2 ^ (2 * k) * ((outNbr G w).card ^ k * (inNbr G w).card ^ k)) *
            (∏ c ∈ children hTree r v, N ^ ((subtree hTree r c).card - 1)) := by
            rw [hdeg_prod]; ring
      _ ≤ N ^ (2 * k) * (∏ c ∈ children hTree r v, N ^ ((subtree hTree r c).card - 1)) :=
            Nat.mul_le_mul_right _ h4k
      _ = N ^ ((subtree hTree r v).card - 1) := hpowN

/-- Equivalence between global digraph homomorphisms `D →g G` and rooted subtree homomorphisms at `r`. -/
private noncomputable def homEquivSigmaSubHom {W : Type*}
    (hTree : T.IsTree) (r : V) (G : Digraph W) :
    (balancedDigraph hTree r →g G) ≃ Σ w : W, SubHom hTree r G r w where
  toFun f :=
    ⟨f r, ⟨fun x => f x.1, rfl, fun x y hadj => f.map_adj' hadj⟩⟩
  invFun p :=
    { toFun := fun v => p.2.1 ⟨v, by rw [subtree_root_eq_univ]; exact Finset.mem_univ v⟩
      map_adj' := fun {u v} hadj =>
        p.2.2.2 ⟨u, by rw [subtree_root_eq_univ]; exact Finset.mem_univ u⟩
          ⟨v, by rw [subtree_root_eq_univ]; exact Finset.mem_univ v⟩ hadj }
  left_inv f := by
    cases f
    rfl
  right_inv p := by
    rcases p with ⟨w, ⟨f, hfr, hmap⟩⟩
    refine Sigma.ext hfr ?_
    cases hfr
    rfl

end FiniteTree

open scoped Classical in
/--
**TAS Trees Conjecture: Trees with a single even-degree vertex.**

Proven case of TAS Trees Conjecture: any tree containing exactly one vertex of even degree
possesses an orientation satisfying the Tournament Anti-Sidorenko inequality `t_{\vec{T}}(G) \le 2^{-e(T)}`.
-/
theorem tournament_anti_sidorenko_single_even_degree_tree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree)
    (hEven : (Finset.univ.filter (fun v => Even (T.degree v))).card = 1) :
    ∃ (D : Digraph V),
      D.IsOrientation T ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
        (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament →
        Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
  obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun v => Even (T.degree v))).card)
  have hr : Even (T.degree r) := (Finset.mem_filter.mp hr_mem).2
  refine ⟨balancedDigraph hTree r, balancedDigraph_isOrientation hTree r, ?_⟩
  intro W _ _ _ G _ hTourn
  set N := Fintype.card W
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hSubRoot : (subtree hTree r r).card = Fintype.card V := by
    rw [subtree_root_eq_univ, Finset.card_univ]
  have hEdges : T.edgeFinset.card = Fintype.card V - 1 := by
    have h := hTree.card_edgeFinset
    omega
  have hCount_eq : Digraph.homCount (balancedDigraph hTree r) G =
      ∑ w : W, Fintype.card (SubHom hTree r G r w) := by
    unfold Digraph.homCount
    rw [Fintype.card_congr (homEquivSigmaSubHom hTree r G), Fintype.card_sigma]
  have hNat :
      Digraph.homCount (balancedDigraph hTree r) G * 2 ^ T.edgeFinset.card ≤
        N ^ Fintype.card V := by
    rw [hCount_eq, hEdges, Finset.sum_mul]
    calc
      ∑ w : W, Fintype.card (SubHom hTree r G r w) * 2 ^ (Fintype.card V - 1)
        ≤ ∑ _w : W, N ^ (Fintype.card V - 1) := by
            refine Finset.sum_le_sum fun w _ => ?_
            have hb := card_subHom_bound hTree hEven hr G hTourn r w
            rwa [hSubRoot] at hb
      _ = N * N ^ (Fintype.card V - 1) := by simp [N]
      _ = N ^ Fintype.card V := by
            rw [← pow_succ', Nat.sub_add_cancel hV_pos]
  have hReal :
      (Digraph.homCount (balancedDigraph hTree r) G : ℝ) * (2 : ℝ) ^ T.edgeFinset.card ≤
        (N : ℝ) ^ Fintype.card V := by
    exact_mod_cast hNat
  unfold Digraph.homDensity
  rw [one_div, inv_pow]
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ Fintype.card V := pow_pos hN_pos _
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ T.edgeFinset.card := pow_pos (by norm_num : (0 : ℝ) < 2) _
  rw [div_le_iff₀ hNpow_pos]
  rw [← le_div_iff₀ h2pow_pos] at hReal
  calc
    (Digraph.homCount (balancedDigraph hTree r) G : ℝ)
      ≤ (N : ℝ) ^ Fintype.card V / (2 : ℝ) ^ T.edgeFinset.card := hReal
    _ = ((2 : ℝ) ^ T.edgeFinset.card)⁻¹ * (N : ℝ) ^ Fintype.card V := by
          rw [div_eq_inv_mul]

end SidorenkoConjecture
