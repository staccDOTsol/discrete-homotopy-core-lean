> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# discrete-homotopy-core-lean

Standalone, zero-import Lean `4.37.1` formalization of the finite graph properties of `Theta` (`fig:theta`) and the all-`n` cube-rounding parity lemma (`Lemma lem:two-roundings`) from **arXiv:2612.44664v1** (Sergei O. Ivanov and Xiaomeng Xu, *"The discrete homotopy hypothesis fails for undirected graphs"*, December 28, 2026).

- **Author / Maintainer:** Jarett Dunn (`@staccoverflow`)
- **License:** MIT
- **Dependencies:** None (zero Mathlib, zero `Std`, zero `import` statements, zero `set_option`)
- **Lean Version:** `leanprover/lean4:v4.37.1` (`-DautoImplicit=false`)
- **Hygiene:** zero `sorry`, zero `native_decide`, zero custom axioms; `3/7` public theorems use **zero axioms** and remaining `4/7` public (`5/8` total incl. private helper) use only `[propext, Classical.choice, Quot.sound]`.

## Honest Scope

This file formalizes the **exact finite graph and cube-coloring combinatorial lemmas** from arXiv:2612.44664v1:

- `theta_basic_properties`: `7` vertices, `8` edges, `b_1 = 2`, irreflexive, symmetric, degrees `(3, 2, 2, 2, 2, 2, 3)` summing to `16`.
- `theta_girth_five`: triangle-free, 4-cycle-free, explicit 5-cycle and 6-cycle witnesses.
- `theta_connected_diam_3`: connected with diameter `3`.
- `cube_dim_le_2_odd_diff_eq_1`, `cube2_opposite_color_adj`: opposite-color vertices in any 2-cube differ in exactly 1 coordinate.
- `cube_face_dim2_opposite_color_adj`: general all-`n` version for any two vertices `u, v` in `{0, 1}^n` with `hdist u v <= 2` and `bparity u != bparity v`.
- `grid_parity_flip`: changing any coordinate of an `Int` grid point by `+1` or `-1` flips coordinate-sum parity.

It does **not** formalize the algebraic topology, cubical nerves, Moore spaces, or the `S^2 v S^2` collapse theorem.

## Public Theorems & Axiom Footprints

| Theorem | Axioms |
| --- | --- |
| `DiscreteHomotopyCore.theta_basic_properties` | none (`0` axioms) |
| `DiscreteHomotopyCore.theta_girth_five` | none (`0` axioms) |
| `DiscreteHomotopyCore.theta_connected_diam_3` | none (`0` axioms) |
| `DiscreteHomotopyCore.cube_dim_le_2_odd_diff_eq_1` | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteHomotopyCore.cube2_opposite_color_adj` | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteHomotopyCore.cube_face_dim2_opposite_color_adj` | `[propext, Classical.choice, Quot.sound]` |
| `DiscreteHomotopyCore.grid_parity_flip` | `[propext, Classical.choice, Quot.sound]` |

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false DiscreteHomotopyCore.lean
shasum -a 256 -c SHA256SUMS.txt
```
