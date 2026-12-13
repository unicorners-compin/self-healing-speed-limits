# Lean 4 Formal Verification & Proof Audit Report

- **Target Manuscript**: *Fundamental Speed Limits of Network Self-Healing: Topology, Pair Influence, and Repair Power* (Overleaf Project `6a8089708e222420b92750e0`, pre-edit snapshot [`source/main.tex`](file://source/main.tex), 3,278 lines; post-audit revision [`source/main_revised.tex`](file://source/main_revised.tex) pushed to Overleaf `main.tex` with Track Changes and verified via `pdflatex` + byte-for-byte readback, patch archived in [`source/overleaf_revision.patch`](file://source/overleaf_revision.patch))
- **Toolchain**: Lean `4.36.0`, Lake `5.0.0`, Mathlib4 `v4.36.0`
- **Codebase**: 7 Lean 4 modules + root + axiom audit (**5,509 lines** total) under [``](file://)
- **Build Status**: `lake build SelfHealingSpeedLimits` passed (`5828 jobs`, **0 errors**, **0 `sorry`**, **0 custom axioms**)
- **Axiom Audit ([`AxiomAudit.lean`](file://AxiomAudit.lean))**: All **38** audited top-level theorems depend exclusively on Lean's standard logical foundations `[propext, Classical.choice, Quot.sound]`.

---

## 1. Executive Verdict

**All 31 formal statements (theorems, propositions, and corollaries) in `main.tex` are mathematically true.** Every inequality direction, algebraic identity, combinatorial formula, Lebesgue/Bochner tail-transfer integral, worst-profile logistic supremum, greedy knapsack LP optimality, tree tightness construction, unicyclic depth-convolution identity, 5-node superadditivity counterexample, and 5-node non-Lyapunov KL distortion counterexample (verified 100% symbolically over `ℝ` with zero floating-point arithmetic) checked out inside the Lean 4 kernel without a single substantive mathematical error in any statement.

However, formalization surfaced **1 genuine logical gap in an appendix proof** (`thm:finite_radius_cert`, Claim 3), **2 undefined/forward-referenced symbols** (`\overline V_w^{\rm ex}` in `cor:heterogeneous_knapsack` and `N_{\rm LB}^{\rm top}` in `thm:two_phase_cumulative`), and **4 minor edge-case/hygiene items** that should be cleaned up before submission.

---

## 2. Theorem-by-Theorem Verification Matrix (31 / 31 Covered)

| # | Manuscript Item | Source Location | Lean 4 Module & Theorems | Status | Notes |
| :-: | :--- | :--- | :--- | :--- | :--- |
| 1 | **Thm `thm:monotonicity`** (Failure–restoration monotonicity) | `main.tex:569` | [`Transfer.lean`](file://SelfHealingSpeedLimits/Transfer.lean): `failure_restoration_monotonicity` | Verified | Arbitrary finite graphs with `ℕ∞` distances |
| 2 | **Thm `thm:dynamic_transfer`** (Exact dynamic distance-tail transfer) | `main.tex:603` | [`Transfer.lean`](file://SelfHealingSpeedLimits/Transfer.lean): `one_sub_aggResponse_eq_integral`, `exact_dynamic_distance_tail_transfer` | Verified | Proved from first principles via Mathlib Bochner FTC (`intervalIntegral.integral_eq_sub_of_hasDerivAt`) |
| 3 | **Cor `cor:discrete`** (Exact discrete transfer) | `main.tex:657` | [`Transfer.lean`](file://SelfHealingSpeedLimits/Transfer.lean): `exact_discrete_transfer` | Verified | — |
| 4 | **Prop `prop:edge_gain`** (Exact single-edge repair gain) | `main.tex:678` | [`Transfer.lean`](file://SelfHealingSpeedLimits/Transfer.lean): `single_edge_edist_update`, `exact_single_edge_repair_gain` | Verified | Proved over `ℕ∞` for arbitrary (possibly disconnected) graphs |
| 5 | **Prop `prop:gain_dichotomy`** (Reconnection–shortcut dichotomy) | `main.tex:757` | [`PowerBounds.lean`](file://SelfHealingSpeedLimits/PowerBounds.lean): `gain_decomposition`, `single_edge_gain_dichotomy` | Verified | — |
| 6 | **Thm `thm:influence_bound`** (Influence-mass & detour-stretch bounds) | `main.tex:770` | [`PowerBounds.lean`](file://SelfHealingSpeedLimits/PowerBounds.lean): `general_influence_mass_bound`, `shortcut_detour_stretch_bounds` | Verified | — |
| 7 | **Prop `prop:batch_influence`** (Batch bound & strict superadditivity) | `main.tex:843` | [`PowerBounds.lean`](file://SelfHealingSpeedLimits/PowerBounds.lean): `general_influence_mass_bound`; [`DistortionAndCert.lean`](file://SelfHealingSpeedLimits/DistortionAndCert.lean): `batch_strict_superadditivity_counterexample` | Verified | Exact symbolic gap `(w(2) - w(3)) / 10 > 0` on 5-node graph |
| 8 | **Cor `cor:topological_speed_limit`** (Topology-derived speed limit) | `main.tex:883` | [`PowerBounds.lean`](file://SelfHealingSpeedLimits/PowerBounds.lean): `topological_speed_limit` | Verified | — |
| 9 | **Thm `thm:two_phase_cumulative`** (Two-phase cumulative speed limit) | `main.tex:907` | [`PowerBounds.lean`](file://SelfHealingSpeedLimits/PowerBounds.lean): `card_connectedComponent_addEdge_lt`, `two_phase_cumulative_speed_limit` | Verified | See Issue #3 (`N_{\rm LB}^{\rm top}` forward-ref) & Note #4 |
| 10 | **Cor `cor:heterogeneous_knapsack`** (Fractional-knapsack bound) | `main.tex:976` | [`PowerBounds.lean`](file://SelfHealingSpeedLimits/PowerBounds.lean): `heterogeneous_knapsack_bound` | Verified | See Issue #2 (undefined `\overline V_w^{\rm ex}`) |
| 11 | **Prop `prop:poly_sandwich`** (Polynomial-time sandwich speed limit) | `main.tex:1007` | [`PowerBounds.lean`](file://SelfHealingSpeedLimits/PowerBounds.lean): `edist_le_card_sub_one`, `poly_sandwich_ceilings` | Verified | See Note #5 (`n ≥ 2` / `e ∈ E^H` hygiene) |
| 12 | **Thm `thm:speed_limit`** (Algorithm-independent repair-power LB) | `main.tex:1063` | [`TimeAndUniversal.lean`](file://SelfHealingSpeedLimits/TimeAndUniversal.lean): `algorithm_independent_speed_limit`, `algorithm_independent_speed_limit_zero` | Verified | — |
| 13 | **Cor `cor:slot`** (One-edge-per-slot lower bound) | `main.tex:1097` | [`TimeAndUniversal.lean`](file://SelfHealingSpeedLimits/TimeAndUniversal.lean): `one_edge_per_slot_lower_bound` | Verified | — |
| 14 | **Thm `thm:proportional`** (Proportional recovery-time bounds) | `main.tex:1145` | [`TimeAndUniversal.lean`](file://SelfHealingSpeedLimits/TimeAndUniversal.lean): `proportional_recovery_lower_bound`, `proportional_recovery_upper_bound` | Verified | Both `0 < ρ_min < 1` and `ρ_min = 1` cases verified |
| 15 | **Thm `thm:worst_profile`** (Worst-profile deficit identity) | `main.tex:1214` | [`TimeAndUniversal.lean`](file://SelfHealingSpeedLimits/TimeAndUniversal.lean): `sup_gain_eq_sup_tail_diff`, `worst_profile_deficit_identity` | Verified | Logistic step-limit tightness proved from first principles |
| 16 | **Cor `cor:uniform_recovery`** (Uniform recovery equivalence) | `main.tex:1230` | [`TimeAndUniversal.lean`](file://SelfHealingSpeedLimits/TimeAndUniversal.lean): `uniform_recovery_equivalence` | Verified | — |
| 17 | **Cor `cor:universal_gain`** (Worst-profile action gain) | `main.tex:1259` | [`TimeAndUniversal.lean`](file://SelfHealingSpeedLimits/TimeAndUniversal.lean): `worst_profile_action_gain` | Verified | — |
| 18 | **Cor `cor:universal_speed_limit`** (Profile-universal speed limit) | `main.tex:1280` | [`TimeAndUniversal.lean`](file://SelfHealingSpeedLimits/TimeAndUniversal.lean): `profile_universal_speed_limit` | Verified | — |
| 19 | **Thm `thm:tree_influence`** (Exact pair influence in a failed tree) | `main.tex:1310` | [`Trees.lean`](file://SelfHealingSpeedLimits/Trees.lean): `exact_tree_pair_influence` | Verified | — |
| 20 | **Cor `cor:tree_product_mass`** (Product-form & uniform demand) | `main.tex:1357` | [`Trees.lean`](file://SelfHealingSpeedLimits/Trees.lean): `tree_product_and_uniform_mass` | Verified | — |
| 21 | **Thm `thm:tree_tight`** (Tight complete-failure speed limit on trees) | `main.tex:1384` | [`Trees.lean`](file://SelfHealingSpeedLimits/Trees.lean): `tree_optimal_count_iff`, `tight_complete_failure_tree_speed_limit` | Verified | Both lower bound AND constructive subtree attainment on every tree |
| 22 | **Thm `thm:unicyclic_decomposition`** (Exact unicyclic shortcut decomp.) | `main.tex:1443` | [`Unicyclic.lean`](file://SelfHealingSpeedLimits/Unicyclic.lean): `UnicyclicSetup.unicyclic_distance_decomposition` | Verified | Full shortest-path characterization across branches & cycle |
| 23 | **Cor `cor:unicycle_linear_mass`** (Linear-time branch-mass eval.) | `main.tex:1505` | [`Unicyclic.lean`](file://SelfHealingSpeedLimits/Unicyclic.lean): `unicycle_linear_mass_suffix` | Verified | — |
| 24 | **Thm `thm:universal_shortcut`** (Exact universal shortcut gain) | `main.tex:1553` | [`Unicyclic.lean`](file://SelfHealingSpeedLimits/Unicyclic.lean): `exact_universal_shortcut_gain` | Verified | Including equality iff common integer threshold |
| 25 | **Cor `cor:unicycle_depth_convolution`** (Depth-convolution repr.) | `main.tex:1589` | [`Unicyclic.lean`](file://SelfHealingSpeedLimits/Unicyclic.lean): `unicycle_depth_convolution_identity` | Verified | See Note #7 (`D_max = 0` complexity phrasing) |
| 26 | **Prop `prop:unicycle_edge_dichotomy`** (Bridge–cycle failure dichotomy) | `main.tex:1635` | [`Unicyclic.lean`](file://SelfHealingSpeedLimits/Unicyclic.lean): `unicycle_bridge_cycle_dichotomy` | Verified | — |
| 27 | **Prop `prop:I_counterexample`** (An edge can increase both $A$ and $I$) | `main.tex:1674` | [`DistortionAndCert.lean`](file://SelfHealingSpeedLimits/DistortionAndCert.lean): `distortion_not_lyapunov_counterexample` | Verified | 100% symbolic over `ℝ` (zero floats); all 4 printed decimals (`0.546212`, `0.023414`, `0.569318`, `0.024098`) verified accurate to 6 d.p. |
| 28 | **Prop `thm:cert_delay`** (Sound certification cannot precede exact sat.) | `main.tex:1731` | [`DistortionAndCert.lean`](file://SelfHealingSpeedLimits/DistortionAndCert.lean): `sound_certification_delay` | Verified | Both first-hitting and persistent certification delays |
| 29 | **Prop `prop:optimal_summary`** (Optimality of summary-conditioned env.) | `main.tex:1775` | [`DistortionAndCert.lean`](file://SelfHealingSpeedLimits/DistortionAndCert.lean): `optimal_summary_envelope` | Verified | — |
| 30 | **Thm `thm:finite_radius_cert`** (Exact finite-radius tail certificate) | `main.tex:1821` | [`DistortionAndCert.lean`](file://SelfHealingSpeedLimits/DistortionAndCert.lean): `finite_radius_kl_key`, `exact_finite_radius_tail_certificate` | **Statement Verified; Appendix Proof Has Gap** | **See Issue #1** (quasiconvexity gap in Claim 3 proof + 4-line replacement) & Note #6 |
| 31 | **Prop `prop:no_lower_service`** (Upper envelope cannot guarantee rec.) | `main.tex:1883` | [`DistortionAndCert.lean`](file://SelfHealingSpeedLimits/DistortionAndCert.lean): `upper_envelope_no_lower_service` | Verified | — |

---

## 3. Detailed Findings (Ordered by Severity)

### Issue #1 — [Proof Gap, Recommended Fix] Appendix Proof of `thm:finite_radius_cert`, Claim 3 (`main.tex:2873-2892`)

- **What the manuscript currently argues** (`main.tex:2873-2892`):
  1. $T_w(\bm x)$ is quasiconvex on the compact box $[0, w(R+1)]^{|\mathcal T_R|}$, so it attains its maximum at an extreme point $\bm x \in \{0, w(R+1)\}^{|\mathcal T_R|}$.
  2. Along extreme points parameterized by $\alpha = \sum_{x_k = w(R+1)} \pi_k$, $dT_w/d\alpha < 0$ strictly for all $\alpha \in [0, \tau_R]$.
  3. The proof then concludes: *"Thus the unique maximum over $[0, w(R+1)]^{|\mathcal T_R|}$ occurs at $\alpha = 0$ (i.e., $x_k = 0$ for all $k \in \mathcal T_R$), which gives \eqref{eq:finite_radius_cert} and proves strictness whenever any $k \in \mathcal T_R$ has $x_k > 0$ (Claim 3)."*
- **Why this step is a logical gap**:
  Quasiconvexity plus strict inequality at all nonzero extreme points does **not** imply strict inequality at non-extreme points $\bm x \in [0, w(R+1)]^{|\mathcal T_R|} \setminus \{\bm 0\}$. A convex combination $\bm x = \lambda \bm 0 + (1-\lambda)\bm v$ ($\lambda \in (0, 1)$) only inherits $f(\bm x) \le \max\{f(\bm 0), f(\bm v)\} = f(\bm 0)$ from quasiconvexity—not $f(\bm x) < f(\bm 0)$. (Explicit 1D counterexample: $f(x) = 1$ on $[0, 1/2]$ and $f(x) = 2(1-x)$ on $[1/2, 1]$ is quasiconvex on $[0, 1]$ with $f(1) = 0 < 1 = f(0)$ at the sole nonzero extreme point, yet $f(1/4) = 1 = f(0)$.)
- **Status of the theorem itself**: **100% TRUE** (verified in Lean as `exact_finite_radius_tail_certificate`).
- **4-line direct replacement proof (no quasiconvexity, no derivatives, proves main bound + Claim 2 + Claim 3 simultaneously)**:
  Set $u := w(R+1) \in (0, 1]$, $A_1 := \sum_{k \in \mathcal T_R} \pi_k w(h_G(k)) \ge 0$, and $H_1 := \sum_{k \in \mathcal T_R} \pi_k w(h_G(k))\ln w(h_G(k))$ (with $0\ln 0 = 0$). Since $w(h_G(k)) \ge u$ for $h_G(k) \le R$ and $0 \le w(h_G(k)) \le u$ for $h_G(k) > R$, we have $H_{\le R} \ge A_{\le R}\ln u$ and $H_1 \le A_1\ln u$. Therefore:
  $$T_w(G) - \left(\frac{H_{\le R}}{A_{\le R}} - \ln A_{\le R}\right) = \frac{A_{\le R} H_1 - A_1 H_{\le R}}{A_{\le R}(A_{\le R}+A_1)} - \ln\!\left(1 + \frac{A_1}{A_{\le R}}\right) \le \frac{A_1(A_{\le R}\ln u - H_{\le R})}{A_{\le R}(A_{\le R}+A_1)} - \ln\!\left(1 + \frac{A_1}{A_{\le R}}\right) \le -\ln\!\left(1 + \frac{A_1}{A_{\le R}}\right).$$
  - Since $A_1 \ge 0$ and $A_{\le R} > 0$, $-\ln(1 + A_1/A_{\le R}) \le 0$, giving \eqref{eq:finite_radius_cert}.
  - Whenever at least one pair $k \in \mathcal T_R$ has $h_G(k) < \infty$, $w(h_G(k)) > 0$ and $\pi_k > 0$ give $A_1 > 0$, hence $-\ln(1 + A_1/A_{\le R}) < 0$ **strictly** (proving Claim 3 directly without any extreme-point argument).
  - Replacing $(A_1, H_1)$ with the distance-$(R+1)$ shell $(A_{\text{step}}, H_{\text{step}})$ (where $H_{\text{step}} = A_{\text{step}}\ln u$ and $A_{\text{step}} \ge 0$) yields $T_{\le R+1} - T_{\le R} \le -\ln(1 + A_{\text{step}}/A_{\le R}) \le 0$, giving Claim 2 immediately.
  *(Note: the informal proof summary at `main.tex:1852` can also be updated to match.)*

### Issue #2 — [Undefined Notation, Recommended Fix] `\overline V_w^{\rm ex}` in `cor:heterogeneous_knapsack` (`main.tex:992, 994, 2581–2588`)

- **Problem**: `cor:heterogeneous_knapsack` and its proof use the symbol $\overline V_w^{\rm ex}$ (e.g., $(D_0 - D_{\rm tar})/\overline V_w^{\rm ex}$ and $F^* = \{e \in F : \widehat\Gamma_w(e)/c(e) = \overline V_w^{\rm ex}\}$), but $\overline V_w^{\rm ex}$ is **never formally defined anywhere in `main.tex`** (only $\overline V_w^{\rm top}$ is defined at `main.tex:873`).
- **Fix**: Explicitly define $\overline V_w^{\rm ex} := \max_{e \in F} \widehat\Gamma_w(e)/c(e)$ inside the statement of `cor:heterogeneous_knapsack` (assuming $\overline V_w^{\rm ex} > 0$, which follows automatically whenever $D_0 > D_{\rm tar}$ and the target is reachable).

### Issue #3 — [Forward Reference, Recommended Fix] `N_{\rm LB}^{\rm top}` in `thm:two_phase_cumulative` (`main.tex:961`)

- **Problem**: `thm:two_phase_cumulative` asserts $N_{\rm LB}^{\rm top} \le N_{\rm LB}^{\rm 2p,top} \le N_{\rm LB}^{\rm 2p,ex} \le N_w^*$ at `main.tex:961`, before the one-edge-per-slot lower bound $N_{\rm LB}$ is formally introduced in `cor:slot` (`main.tex:1106`), and $N_{\rm LB}^{\rm top}$ is never given an explicit displayed definition.
- **Fix**: Define $N_{\rm LB}^{\rm top} := \lceil (D_0 - D_{\rm tar}) / \overline\Gamma_{\rm top} \rceil$ (with $\overline\Gamma_{\rm top} = \max_{e \in F} \max\{\widehat\Gamma_{\rm top}^{\rm rec}(e), \widehat\Gamma_{\rm top}^{\rm sh}(e)\}$) directly at `main.tex:960-961`, or add a brief inline definition referencing `cor:slot`.

### Issue #4 — [Minor Edge-Case Hygiene] `thm:two_phase_cumulative` (`main.tex:943`)

- Equation \eqref{eq:two_phase_lb} defines $N_{\rm LB}^{\rm 2p,ex} := \min\{q \in \{1, \dots, |F|\} : B_w^{\rm 2p}(q) \ge D_0 - D_{\rm tar}\}$. This implicitly assumes $A_{\rm tar} > A_w(G_0)$ (so $D_0 > D_{\rm tar}$ and $q \ge 1$) and that the target is reachable from $G_0$ (so the set is nonempty and $|F| \ge 1$). Adding *"for $D_{\rm tar} < D_0$ and a reachable target"* (matching the explicit condition in `thm:speed_limit` / `thm:proportional`) removes the vacuous $q = 0$ / empty-set edge case.

### Issue #5 — [Minor Edge-Case Hygiene] `prop:poly_sandwich` (`main.tex:1012, 1024`)

- Line 1012 writes $\overline s(e) := \min\{h_{G_0}(u,v)-1, n-2\}$. Since $\Omega \neq \varnothing$ of distinct unordered pairs already implies $n \ge 2$ (and any shortcut state requires a cycle, so $n \ge 3$), $n - 2 \ge 0$ holds automatically, though stating $n \ge 2$ is cleaner.
- Line 1024 writes *"if $e$ is a bridge of $G^{\HH}$ separating $V$ into $(A_e, B_e)$"*, which assumes $G^{\HH}$ is connected (the standard healthy-graph assumption); if $G^{\HH}$ could ever be disconnected, $(A_e, B_e)$ simply denotes the two connected components of the endpoints of $e$ in $G^{\HH} - e$.

### Issue #6 — [Minor Wording Precision] `thm:finite_radius_cert`, Claim 3 (`main.tex:1845-1848`)

- Claim 3 writes *"any trajectory whose exact hitting state $G_{\ell^*}$ has finite diameter exceeding $R$ and satisfies $I_w(G_{\ell^*}) \le I_{\rm tar} < U_{\mathcal S_R}(\mathcal S_R(G_{\ell^*}); w)$ incurs a strictly positive certification delay $\Delta T_I^{\rm cert}(R) > 0$."*
- The statement is completely true (under strictly positive step durations $c_\ell > 0$, any uncertified hitting state cannot be certified until at least step $\ell^* + 1$, giving $s_{\ell^*+1} - s_{\ell^*} > 0$). Note that *"finite diameter exceeding $R$"* is stronger than necessary: even a disconnected state $G_{\ell^*}$ (infinite diameter) with at least one connected pair having $R < h_{G_{\ell^*}}(k) < \infty$ already satisfies $I_w < U_{\mathcal S_R}$.

### Issue #7 — [Minor Edge-Case Hygiene] `cor:unicycle_depth_convolution` (`main.tex:1615`)

- The memory bound $O(\ell D_{\max})$ assumes $D_{\max} \ge 1$; for a pure cycle with no hanging trees ($D_{\max} = 0$), writing $O(\ell (D_{\max} + 1))$ avoids the $O(0)$ edge case.

---

## 4. Axiom Audit Summary

Running `lake env lean AxiomAudit.lean` confirms that **all 38 audited theorems** across all 7 modules depend **only** on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms, zero floating-point/native-decide shortcuts).

| Module | Lines | Audited Theorems | Axioms |
| :--- | :-: | :-: | :--- |
| [`Basic.lean`](file://SelfHealingSpeedLimits/Basic.lean) | 489 | Core defs & lemmas | Standard only |
| [`Transfer.lean`](file://SelfHealingSpeedLimits/Transfer.lean) | 465 | 6 | `[propext, Classical.choice, Quot.sound]` |
| [`PowerBounds.lean`](file://SelfHealingSpeedLimits/PowerBounds.lean) | 1,273 | 8 | `[propext, Classical.choice, Quot.sound]` |
| [`TimeAndUniversal.lean`](file://SelfHealingSpeedLimits/TimeAndUniversal.lean) | 446 | 9 | `[propext, Classical.choice, Quot.sound]` |
| [`Trees.lean`](file://SelfHealingSpeedLimits/Trees.lean) | 1,004 | 4 | `[propext, Classical.choice, Quot.sound]` |
| [`Unicyclic.lean`](file://SelfHealingSpeedLimits/Unicyclic.lean) | 1,080 | 5 | `[propext, Classical.choice, Quot.sound]` |
| [`DistortionAndCert.lean`](file://SelfHealingSpeedLimits/DistortionAndCert.lean) | 684 | 6 | `[propext, Classical.choice, Quot.sound]` |

---

## 5. Reproducing Verification

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd lean4
lake build SelfHealingSpeedLimits
lake env lean AxiomAudit.lean
lake env lean TighterAxiomAudit.lean
```
