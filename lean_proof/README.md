# `TorusVR` — Lean 4 Formalization

Zero-dependency Lean 4 (`leanprover/lean4:v4.37.1`) formalization of the combinatorial, metric, clique-classification, discrete-Morse, Mayer–Vietoris, and Euler-characteristic theorems in:

> *Complete Characterization of the Torus-Grid Vietoris–Rips $3$-Sphere Conjecture at Scale $\lfloor n/2 \rfloor + 1$*

## Design Guarantees

- **Zero external dependencies:** Uses Lean 4 core only (`lakefile.toml` requires no Mathlib or third-party packages), ensuring fast builds (~1 minute total from clean state) and long-term stability.
- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms:** Every finite computation (including `vr_6_4_reduced_euler_char`, `winding5_mv_chain_verification`, `n5_gluing_and_disjointness`, and `n10_gluing_and_disjointness`) is reduced inside Lean's trusted kernel via `decide` / `rfl`.
- **Standard axioms only:** Every public theorem depends solely on `[propext, Classical.choice, Quot.sound]`.

## Module Overview (5,301 lines, 96 public theorems)

| Module | Lines | Public Thms | Paper Coverage | Key Theorems |
| :--- | ---: | ---: | :--- | :--- |
| `TorusVR.Basic` | 801 | 36 | Sec. 2–3, Lemma 4.1 | `strip_row_domination`, `min_arc_unique`, `even_antipodal_rows_span`, `even_antipodal_not_spanLe`, `cyclic_three_witness` |
| `TorusVR.OddCase` | 1,141 | 18 | Sec. 4 (all $n = 2m+1 \ge 7$) | `odd_cn_span_lemma`, `odd_long_arc_lemma`, `odd_antipodal_pair_lemma`, `odd_no_superspan`, `odd_four_tips_equation`, `l1_ball_*`, `twisted_diamond_*` |
| `TorusVR.EvenCase` | 1,465 | 17 | Sec. 5 ($n = 2m$, $m = 4$ or $m \ge 6$) | `even_step1_boundary`, `even_step2_pair_bound_norm`, `even_five_clique_span_lemma`, `even_long_arc_lemma`, `even_antipodal_pair_lemma`, `even_no_superspan`, `even_four_tips_equation`, `double_twisted_diamond_*` |
| `TorusVR.MorseAndExceptional` | 739 | 18 | Morse matching, Thm. 6.3, Sec. 6.3 | `perfect_acyclic_morse_matching`, `winding5_clique_and_centers`, `winding5_mv_chain_verification`, `winding5_signed_area_degree`, `small_n_full_simplex`, `n4_k3_cross_polytope`, `vr_6_4_reduced_euler_char` |
| `TorusVR.ExceptionalClassification` | 1,124 | 7 | Props. 6.1–6.2 & gluing for $(5,3)$ and $(10,6)$ | `n5_unique_y_per_col`, `n5_superspan_x_classification`, `n5_complete_outside_classification`, `n5_gluing_and_disjointness`, `n10_winding3_ordered_dichotomy`, `n10_complete_outside_dichotomy`, `n10_gluing_and_disjointness` |
| `TorusVR` | 31 | — | Root import | Imports all 5 modules |

## Build & Verification Commands

```bash
# Full build (0 errors, 0 warnings)
lake build

# Verify axiom footprint of all 38 main theorems
lake env lean --stdin <<'EOF'
import TorusVR
#print axioms TorusVR.strip_row_domination
#print axioms TorusVR.min_arc_unique
#print axioms TorusVR.even_antipodal_rows_span
#print axioms TorusVR.even_antipodal_not_spanLe
#print axioms TorusVR.cyclic_three_witness
#print axioms TorusVR.odd_cn_span_lemma
#print axioms TorusVR.odd_long_arc_lemma
#print axioms TorusVR.odd_antipodal_pair_lemma
#print axioms TorusVR.odd_no_superspan
#print axioms TorusVR.odd_four_tips_equation
#print axioms TorusVR.l1_ball_is_clique
#print axioms TorusVR.l1_ball_subset_of_tips
#print axioms TorusVR.l1_ball_center_and_tips
#print axioms TorusVR.twisted_diamond_is_clique
#print axioms TorusVR.twisted_diamond_subset_of_tips
#print axioms TorusVR.twisted_diamond_center_and_tips
#print axioms TorusVR.even_five_clique_span_lemma
#print axioms TorusVR.even_long_arc_lemma
#print axioms TorusVR.even_antipodal_pair_lemma
#print axioms TorusVR.even_no_superspan
#print axioms TorusVR.even_four_tips_equation
#print axioms TorusVR.double_twisted_diamond_is_clique
#print axioms TorusVR.double_twisted_diamond_subset_of_tips
#print axioms TorusVR.double_twisted_diamond_center_and_tips
#print axioms TorusVR.perfect_acyclic_morse_matching
#print axioms TorusVR.winding5_clique_and_centers
#print axioms TorusVR.winding5_mv_chain_verification
#print axioms TorusVR.winding5_signed_area_degree
#print axioms TorusVR.small_n_full_simplex
#print axioms TorusVR.n4_k3_cross_polytope
#print axioms TorusVR.vr_6_4_reduced_euler_char
#print axioms TorusVR.n5_unique_y_per_col
#print axioms TorusVR.n5_superspan_x_classification
#print axioms TorusVR.n5_complete_outside_classification
#print axioms TorusVR.n5_gluing_and_disjointness
#print axioms TorusVR.n10_winding3_ordered_dichotomy
#print axioms TorusVR.n10_complete_outside_dichotomy
#print axioms TorusVR.n10_gluing_and_disjointness
EOF
```
