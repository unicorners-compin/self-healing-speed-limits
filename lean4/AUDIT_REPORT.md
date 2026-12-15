# Lean 4 Formal Verification & Proof Audit Report

- **Accompanying Manuscript**: *Fundamental Speed Limits of Network Self-Healing: Topology, Pair Influence, and Repair Power* (Zhiyuan Ren, Xidian University, 2026)
- **Toolchain**: Lean `4.36.0`, Lake `5.0.0`, Mathlib4 `v4.36.0` (pinned in [`lean-toolchain`](lean-toolchain))
- **Codebase**: **8 core modules** (`9,238` LOC) + root import & two axiom-audit drivers (**`9,352` LOC total**)
- **Build Status**: `lake build` passes with **0 errors**, **0 `sorry`**, **0 custom axioms**
- **Axiom Audit**: All **63 audited top-level theorems** (`38` in [`AxiomAudit.lean`](AxiomAudit.lean) + `25` in [`TighterAxiomAudit.lean`](TighterAxiomAudit.lean)) depend exclusively on Lean 4's three standard logical axioms: `[propext, Classical.choice, Quot.sound]`.

---

## 1. Executive Verdict

**All 36 formal results across the main manuscript and Supplementary Material (63 top-level Lean 4 theorems) are machine-verified in the Lean 4 kernel with zero `sorry` placeholders and zero custom axioms.**

- Every inequality direction, algebraic identity, Lebesgue/Bochner tail-transfer integral, worst-profile logistic supremum, greedy knapsack LP optimality, path-cut dual certificate, solver-free cost-splitting bound, combinatorial tightening, exact tree tightness construction, unicyclic depth-convolution identity, and concrete separation/counterexample (verified symbolically over `ℝ` with zero floating-point arithmetic) checks out inside the Lean 4 kernel.
- During the audit of the initial draft, formalization surfaced **one genuine logical gap in an appendix proof** (the quasiconvexity extreme-point step in Claim 3 of `thm:finite_radius_cert`) plus several minor notation/hygiene items (undefined `\overline V_w^{\rm ex}`, forward reference to `N_{\rm LB}^{\rm top}`, and `D_{\max} = 0` complexity phrasing). All of these were resolved directly in the final manuscript and Supplementary Material, including replacing the Claim 3 proof with a direct 4-line inequality requiring neither quasiconvexity nor derivatives.

---

## 2. Module-by-Module Summary

| Lean 4 Module | LOC | Audited Theorems | `sorry` | Axioms |
| :--- | --: | --: | :-: | :--- |
| [`SelfHealingSpeedLimits/Basic.lean`](SelfHealingSpeedLimits/Basic.lean) | 489 | Core defs & lemmas | 0 | Standard only |
| [`SelfHealingSpeedLimits/Transfer.lean`](SelfHealingSpeedLimits/Transfer.lean) | 465 | 6 | 0 | `[propext, Classical.choice, Quot.sound]` |
| [`SelfHealingSpeedLimits/PowerBounds.lean`](SelfHealingSpeedLimits/PowerBounds.lean) | 1,273 | 8 | 0 | `[propext, Classical.choice, Quot.sound]` |
| [`SelfHealingSpeedLimits/TimeAndUniversal.lean`](SelfHealingSpeedLimits/TimeAndUniversal.lean) | 446 | 9 | 0 | `[propext, Classical.choice, Quot.sound]` |
| [`SelfHealingSpeedLimits/Trees.lean`](SelfHealingSpeedLimits/Trees.lean) | 1,004 | 4 | 0 | `[propext, Classical.choice, Quot.sound]` |
| [`SelfHealingSpeedLimits/Unicyclic.lean`](SelfHealingSpeedLimits/Unicyclic.lean) | 1,080 | 5 | 0 | `[propext, Classical.choice, Quot.sound]` |
| [`SelfHealingSpeedLimits/DistortionAndCert.lean`](SelfHealingSpeedLimits/DistortionAndCert.lean) | 684 | 6 | 0 | `[propext, Classical.choice, Quot.sound]` |
| [`SelfHealingSpeedLimits/TighterBounds.lean`](SelfHealingSpeedLimits/TighterBounds.lean) | 3,797 | 25 | 0 | `[propext, Classical.choice, Quot.sound]` |
| Root & Audit Drivers (`SelfHealingSpeedLimits.lean`, `AxiomAudit.lean`, `TighterAxiomAudit.lean`) | 114 | — | 0 | Audit verification scripts |
| **Total** | **9,352** | **63** | **0** | **Standard axioms only** |

---

## 3. Core Theory & Exact Topology Matrix (38 Audited Theorems — `AxiomAudit.lean`)

| Manuscript Location | Result | Lean 4 Module & Audited Theorem(s) | Notes |
| :--- | :--- | :--- | :--- |
| Main Thm II.3 | Monotonicity & exact continuous distance-tail transfer | [`Transfer.lean`](SelfHealingSpeedLimits/Transfer.lean): `failure_restoration_monotonicity`, `one_sub_aggResponse_eq_integral`, `exact_dynamic_distance_tail_transfer` | Proved from first principles via Mathlib Bochner FTC |
| Main Cor II.4 | Exact discrete transfer & single-edge repair gain | [`Transfer.lean`](SelfHealingSpeedLimits/Transfer.lean): `exact_discrete_transfer`, `single_edge_edist_update`, `exact_single_edge_repair_gain` | Arbitrary finite graphs with `ℕ∞` distances |
| Main Thm II.5 | Worst-profile deficit identity & uniform recovery | [`TimeAndUniversal.lean`](SelfHealingSpeedLimits/TimeAndUniversal.lean): `worst_profile_deficit_identity`, `uniform_recovery_equivalence` | Logistic step-limit tightness proved from first principles |
| Main Eq. (9), Supp S-I | Algorithm-independent speed limit, slot & proportional laws, universal gain/speed limit | [`TimeAndUniversal.lean`](SelfHealingSpeedLimits/TimeAndUniversal.lean): `algorithm_independent_speed_limit`, `algorithm_independent_speed_limit_zero`, `one_edge_per_slot_lower_bound`, `proportional_recovery_lower_bound`, `proportional_recovery_upper_bound`, `worst_profile_action_gain`, `profile_universal_speed_limit` | Both $0<\rho_{\min}<1$ and $\rho_{\min}=1$ cases verified |
| Main Thm III.1 | Reconnection–shortcut dichotomy, detour-stretch & batch non-additivity | [`PowerBounds.lean`](SelfHealingSpeedLimits/PowerBounds.lean): `gain_decomposition`, `single_edge_gain_dichotomy`, `general_influence_mass_bound`, `shortcut_detour_stretch_bounds`; [`DistortionAndCert.lean`](SelfHealingSpeedLimits/DistortionAndCert.lean): `batch_strict_superadditivity_counterexample` | Exact symbolic gap $(w(2)-w(3))/10>0$ on 5-node graph |
| Main Thm III.2, Supp S-I | Topological speed limit, two-phase cumulative, heterogeneous knapsack, poly sandwich | [`PowerBounds.lean`](SelfHealingSpeedLimits/PowerBounds.lean): `topological_speed_limit`, `two_phase_cumulative_speed_limit`, `heterogeneous_knapsack_bound`, `poly_sandwich_ceilings` | Full greedy fractional-knapsack optimality over `ℝ` |
| Main Thm IV.1, Supp S-I | Exact tree pair influence, product mass, universally tight tree speed limit | [`Trees.lean`](SelfHealingSpeedLimits/Trees.lean): `exact_tree_pair_influence`, `tree_product_and_uniform_mass`, `tree_optimal_count_iff`, `tight_complete_failure_tree_speed_limit` | Both lower bound and constructive attainment on every tree |
| Main Thm IV.2, Supp S-I | Unicyclic decomposition, linear suffix mass, universal shortcut, depth convolution, bridge–cycle dichotomy | [`Unicyclic.lean`](SelfHealingSpeedLimits/Unicyclic.lean): `UnicyclicSetup.unicyclic_distance_decomposition`, `unicycle_linear_mass_suffix`, `exact_universal_shortcut_gain`, `unicycle_depth_convolution_identity`, `unicycle_bridge_cycle_dichotomy` | Full shortest-path characterization across cycle & hanging branches |
| Main Prop V.1 | Non-monotonicity of response distortion $I_w$ | [`DistortionAndCert.lean`](SelfHealingSpeedLimits/DistortionAndCert.lean): `distortion_not_lyapunov_counterexample` | 100% symbolic over `ℝ` (zero floats); all printed decimals certified |
| Main Thm V.2, Supp S-I | Certification delay, optimal summary envelope, exact finite-radius tail certificate, operational scope | [`DistortionAndCert.lean`](SelfHealingSpeedLimits/DistortionAndCert.lean): `sound_certification_delay`, `optimal_summary_envelope`, `exact_finite_radius_tail_certificate`, `upper_envelope_no_lower_service` | Includes the direct 4-line strictness proof replacing the draft's quasiconvexity gap |

---

## 4. Multi-Edge Path-Cut Duality & Combinatorial Tightenings (25 Audited Theorems — `TighterAxiomAudit.lean`)

All 25 theorems reside in [`SelfHealingSpeedLimits/TighterBounds.lean`](SelfHealingSpeedLimits/TighterBounds.lean) (`3,797` LOC):

| Block | Manuscript Location | Audited Lean 4 Theorems | What Is Certified |
| :---: | :--- | :--- | :--- |
| 1 | Main Thm III.3 | `budDistFloor_le_edist`, `costDistFloor_le_edist`, `aggResponse_le_budUpper`, `aggResponse_le_costUpper`, `tail_budLower_le`, `univDeficit_budLower_le`, `separation1_serial_P4` | Failed-edge-budget & cost-budget distance floors, profile/universal envelopes, and strict serial-complementarity separation on $P_4$ |
| 2 | Main Thm III.4, Cor III.5, Cor III.6(1) | `fractional_rcut_ineq`, `cost_split_cell_knapsack_bound`, `master_dual_speed_limit_subset`, `master_dual_speed_limit_schedule`, `budget_gated_dual_cert`, `universal_dual_speed_limit`, `master_dual_recovers_knapsack`, `separation2_two_corridor` | Distance-tail $r$-cut lemma, solver-free cost-splitting cell-knapsack bound ($T_{\rm LB}^{\rm split}, T_{\rm LB}^{\rm ess}, T_{\rm LB}^{\rm rel}$), master path-cut dual (subsets & schedules), profile-universal dual, dominance over knapsack, and strict 2-corridor separation |
| 3 | Main Prop III.7(i), Supp S-I | `two_phase_disj_role_sound_and_dom`, `two_phase_hetero_dual_cert_and_dom`, `separation3_twin_star` | Disjoint-role two-phase matching, 3-scalar heterogeneous dual, dominance over `2p`, and strict twin-star separation |
| 4 | Main Prop III.7(iii), Supp S-I | `general_merge_convexity_prod` | General initial-component merge convexity under product-form priors |
| 5 | Main Prop III.7(ii), Supp S-I | `contraction_forest_invariant`, `reconnection_gated_shortcut` | Contraction-forest acyclicity (Kruskal ceiling) & reconnection-gated shortcut ceilings |
| 6 | Main Prop III.7(iv), Cor III.6(2), Supp S-I | `component_diameter_dist_cap`, `sharp_sh_ceiling_sound_and_dom`, `forbidden_parallel_class_and_bip_rec`, `fixed_radius_step_profile_univ_bound` | Component-diameter distance cap, sharp shortcut ceiling, parallel-deleted bipartite-cut reconnection bound, and fixed-radius universal bound $N_{{\rm LB},\infty}^{\rm radius}$ |

---

## 5. Proof-Audit Defect Caught and Fixed Prior to Submission

In the pre-audit draft's appendix proof of `thm:finite_radius_cert` (Claim 3), quasiconvexity on the box $[0, w(R+1)]^{|\mathcal T_R|}$ together with $d\widetilde I_w/d\alpha < 0$ at nonzero extreme points was used to claim strict inequality at all nonzero interior points $\bm x \in [0, w(R+1)]^{|\mathcal T_R|}\setminus\{\bm 0\}$. That step is logically insufficient because a quasiconvex function can remain flat on a segment connecting $\bm 0$ to an extreme point before strictly decreasing.

Lean formalization (`exact_finite_radius_tail_certificate`) confirmed the theorem statement is 100% true and supplied a direct 4-line algebraic proof (now incorporated in Supplementary Material Section S-III): setting $u := w(R+1)$, $A_1 := \sum_{k\in\mathcal T_R}\pi_k w(h_G(k))$, and $H_1 := \sum_{k\in\mathcal T_R}\pi_k w(h_G(k))\ln w(h_G(k))$ yields $H_{\le R} \ge A_{\le R}\ln u$ and $H_1 \le A_1\ln u$, whence
$$\widetilde I_w(G) - \left(\frac{H_{\le R}}{A_{\le R}} - \ln A_{\le R}\right) \le -\ln\!\left(1 + \frac{A_1}{A_{\le R}}\right) \le 0,$$
with strict inequality whenever $A_1 > 0$ (i.e., any pair $k\in\mathcal T_R$ has finite distance $h_G(k) < \infty$).

---

## 6. Reproducing Verification

```bash
cd lean4
lake exe cache get   # optional: fetch prebuilt Mathlib oleans
lake build
lake env lean AxiomAudit.lean
lake env lean TighterAxiomAudit.lean
```

Every audited theorem prints strictly:
```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```
with zero `sorryAx` and zero custom axioms.
