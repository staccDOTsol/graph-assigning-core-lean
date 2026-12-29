> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# graph-assigning-core-lean

Standalone, zero-import Lean `v4.37.1` formalization of group-connectivity strength threshold monotonicity, complementary bond-shore assigning symmetry, and the universal wheel assigning characterization of elements of exact order `d` in any finite abelian group from:

- Houshan Fu, *"Multiplicities of Graph Assignings and Group Connectivity"*, `arXiv:2612.45244v1` (December 28, 2026).

Author: Jarett Dunn (`@staccoverflow`). License: MIT.

## Scope

This file formalizes the core algebraic, threshold, and assigning lemmas with zero external dependencies (`0` imports, `0` `set_option`, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`):

- Cleared-denominator strict antitonicity of the group-connectivity strength threshold `(g - 1) / (g - 2)` (`strength_threshold_strict_anti`, `strength_threshold_gt_one`, `strength_threshold_table`).
- Minimal zero-import additive abelian group structure (`AddAbGroup`), complementary bond-shore zero-sum symmetry (`shore_complement_zero_iff`), universal wheel assigning characterization of exact order `d` (`wheel_assigning_iff_exact_order`), uniqueness of exact order (`exact_order_unique`), and exact cyclic order counts (`z4_order_counts`).
- Exact `(v, e)` counts of the three excluded minors `W_4`, `K_{2,4}`, and `Theta_{2,3,3}` (`excluded_minors_ve`).

It does not formalize the full excluded-minor characterization of outerplanar graphs or the graph-strength connectivity theorem.

## Theorems and Axioms

Verified with `lean -DautoImplicit=false GraphAssigningCore.lean` on Lean `v4.37.1` (`0` errors, `0` warnings).

| Theorem (`GraphAssigningCore.*`) | Axioms |
| --- | --- |
| `strength_threshold_table` | none (`0` axioms) |
| `add_zero_eq` | none (`0` axioms) |
| `add_neg_eq` | none (`0` axioms) |
| `shore_complement_zero_iff` | none (`0` axioms) |
| `wheel_assigning_iff_exact_order` | none (`0` axioms) |
| `z4_order_counts` | none (`0` axioms) |
| `excluded_minors_ve` | none (`0` axioms) |
| `strength_threshold_strict_anti` | `[propext, Classical.choice, Quot.sound]` |
| `strength_threshold_gt_one` | `[propext, Classical.choice, Quot.sound]` |
| `exact_order_unique` | `[propext, Classical.choice, Quot.sound]` |

## Reproduce

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false GraphAssigningCore.lean
sha256sum -c SHA256SUMS.txt
```
