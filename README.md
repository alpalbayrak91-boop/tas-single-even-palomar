# Tournament Anti-Sidorenko for Single-Even-Degree Trees (`SidorenkoConjecture.tournament_anti_sidorenko_single_even_degree_tree`), in Lean 4

This repository contains a machine-checked Lean 4 proof of `SidorenkoConjecture.tournament_anti_sidorenko_single_even_degree_tree` from [`FormalConjectures/Wikipedia/SidorenkoConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/SidorenkoConjecture.lean) in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures):

- **`SidorenkoConjecture.tournament_anti_sidorenko_single_even_degree_tree`**: Every finite tree `T` containing exactly one vertex of even degree admits an orientation `D` such that for every finite nonempty tournament `G`, `Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card`.

The target theorem statement and `Digraph` helper definitions in `Challenge.lean` match `FormalConjectures/Wikipedia/SidorenkoConjecture.lean` and `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean` (`80b5e122847483703fb0590189ef3d101a9f1f76`) character-for-character.

## Proof overview

1. **Rooted child-parity invariant**: Rooting `T` at its unique even-degree vertex `r` guarantees that every vertex `v` (both `r` and all non-root odd-degree vertices, which lose one incident edge to their parent) has an even number `2 * k_v` of children in the rooted tree.
2. **Balanced orientation (`balancedDigraph`)**: Partition each vertex's children into equal-sized `outChildren` and `inChildren` subsets of cardinality `k_v`, directing edges `v → c` for `c ∈ outChildren` and `c → v` for `c ∈ inChildren`.
3. **Strong subtree induction (`card_subHom_bound`)**: By strong induction on rooted subtree size `|S(v)|`, for every target vertex `w` of any tournament `G` on `N = |W|` vertices, the number `h(v, w)` of rooted homomorphisms `D|_{S(v)} →g G` mapping `v ↦ w` satisfies `h(v, w) * 2^(|S(v)| - 1) ≤ N^(|S(v)| - 1)`, using `4 * d⁺(w) * d⁻(w) ≤ (d⁺(w) + d⁻(w))^2 ≤ N^2` across the `k_v` balanced `(out, in)` child pairs.
4. **Global density bound**: Summing over `w : W` at `v = r` (where `|S(r)| = |V|` and `|E(T)| = |V| - 1`) gives `homCount D G * 2^|E(T)| ≤ N^|V|`, and dividing by `N^|V| > 0` yields `Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card`.

## Layout

- `Challenge.lean`: verbatim target theorem statement (`sorry`) and `Digraph` helper definitions.
- `Solution.lean`: root solution module exporting the proved declaration.
- `TasSingleEven/TournamentAntiSidorenko.lean`: full unconditional symbolic proof (zero `decide`, zero `native_decide`).
- `comparator.json`, `formalization.yaml`: [Palomar](https://palomar-registry.org/) configuration and v0.4 metadata.

## Checking

```text
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Built with Lean `v4.37.0-rc1` and Mathlib pinned in `lake-manifest.json`. The theorem depends only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Provenance and disclosure

All Lean source code was written by AI coding agents and mechanically checked by Lean, NanoDa, and `con-ron` via `lake comparator`; no human edited the Lean source or reviewed the proof line by line. Full provenance metadata is recorded in `formalization.yaml`.

Palomar submissions go through <https://submit.palomar-registry.org/>.

## References

- *Anti-Sidorenko trees in tournaments*, <https://arxiv.org/abs/2605.14138>.
