import SelfHealingSpeedLimits.Unicyclic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Distortion Counterexample, Batch Superadditivity, Certification Delay,
  Finite-Radius Certificate, and Operational Scope

Formalizes Sections 10–12 (`sec:imbalance`, `sec:certification`, `sec:scope`)
and the 5-node superadditivity counterexample of Section 5 (`prop:batch_influence`) of `main.tex`:
- **Proposition `prop:I_counterexample`**: Exact 5-node graph `G` with `E = {{0,1},{0,3},{0,4},{1,2}}`
  and `w(h) = (1 + exp(h - 2))⁻¹`: adding `e = {3, 4}` strictly increases BOTH `A_w` and `I_w`
  (proved 100% symbolically in `ℝ` using Mathlib exponential bounds, zero floating point!).
- **Proposition `prop:batch_influence` (strict superadditivity)**: On the exact same 5-node graph
  `G` with batch `R = {{3, 4}, {2, 3}}`, proves symbolically that
  `Γ_w(G, R) - (Γ_w(G, {3,4}) + Γ_w(G, {2,3})) = (w(2) - w(3)) / 10 > 0`.
- **Proposition `thm:cert_delay`**: Sound certification cannot precede exact satisfaction
  (`T_I^{exact} ≤ T_I^{cert}` and persistent `T̄_I^{exact} ≤ T̄_I^{cert}`).
- **Proposition `prop:optimal_summary`**: Optimality of the summary-conditioned envelope `U_S^*`.
- **Theorem `thm:finite_radius_cert`**: Exact finite-radius `R`-hop tail certificate `I_w(G) ≤ U_{S_R}`,
  zero relaxation on disconnected tails (Claim 1), horizon monotonicity `U_{S_{R+1}} ≤ U_{S_R}` and
  exactness beyond max finite distance (Claim 2), and strict inequality `U_{S_R} > I_w(G)` whenever
  any connected pair lies beyond `R`, yielding strict certification delay (Claim 3).
- **Proposition `prop:no_lower_service`**: An upper envelope `s_k(ξ) ≤ w(h_G(k))` implies no
  positive lower bound on realized aggregate service `S_π(ξ)`.
-/

namespace SelfHealing

open Finset BigOperators SimpleGraph

/-! ### Part 1: 5-Node Concrete Graph (`prop:I_counterexample` & `prop:batch_influence`) -/

namespace FiveNodeCounterexample

/-- Concrete 5-node graph `G` with `V = Fin 5`, `E = {{0,1},{0,3},{0,4},{1,2}}` (`main.tex:1676-1679`). -/
def G5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 3), s(0, 4), s(1, 2)}

/-- `G5 + {3, 4}`. -/
def G5_e34 : SimpleGraph (Fin 5) := DemandPrior.addEdge G5 3 4

/-- `G5 + {2, 3}`. -/
def G5_e23 : SimpleGraph (Fin 5) := DemandPrior.addEdge G5 2 3

/-- Batch-restored graph `G5 + {{3, 4}, {2, 3}}`. -/
def G5_batch : SimpleGraph (Fin 5) :=
  DemandPrior.addEdges G5 {s(3, 4), s(2, 3)}

/-- Exact shortest-path distance table for `G5` (`main.tex:2833`). -/
def dG5 : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 1 | 0, 4 => 1
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 2
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 3 | 2, 4 => 3
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 0 | 3, 4 => 2
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 2 | 4, 4 => 0

/-- Exact shortest-path distance table for `G5 + {3, 4}`. -/
def dG5_e34 : Fin 5 → Fin 5 → ℕ
  | 3, 4 => 1 | 4, 3 => 1
  | x, y => dG5 x y

/-- Exact shortest-path distance table for `G5 + {2, 3}`. -/
def dG5_e23 : Fin 5 → Fin 5 → ℕ
  | 2, 3 => 1 | 3, 2 => 1
  | x, y => dG5 x y

/-- Exact shortest-path distance table for `G5 + {{3, 4}, {2, 3}}`. -/
def dG5_batch : Fin 5 → Fin 5 → ℕ
  | 3, 4 => 1 | 4, 3 => 1
  | 2, 3 => 1 | 3, 2 => 1
  | 2, 4 => 2 | 4, 2 => 2
  | x, y => dG5 x y

/-- Generic exact distance-table verifier on any `SimpleGraph (Fin 5)`:
if `d x y = 0 ↔ x = y`, every edge `(a, b)` satisfies `d a y ≤ d b y + 1`,
and every `(x, y)` with `d x y > 0` has a neighbor `z` of `x` with `d z y + 1 = d x y`,
then `G.edist x y = d x y` for ALL `x, y : Fin 5`! -/
lemma edist_eq_table' {G : SimpleGraph (Fin 5)} (d : Fin 5 → Fin 5 → ℕ)
    (hzero : ∀ x y, d x y = 0 ↔ x = y)
    (hstep_lo : ∀ a b y, G.Adj a b → d a y ≤ d b y + 1)
    (hstep_hi : ∀ x y, 0 < d x y → ∃ z, G.Adj x z ∧ d z y + 1 = d x y) :
    ∀ x y : Fin 5, G.edist x y = (d x y : ℕ∞) := by
  have hlo : ∀ {x y : Fin 5} (p : G.Walk x y), d x y ≤ p.length := by
    intro x y p
    induction p with
    | nil => simp [(hzero _ _).mpr rfl]
    | @cons a b c hadj _ ih =>
      simp only [SimpleGraph.Walk.length_cons]
      have := hstep_lo a b c hadj
      omega
  have hhi : ∀ k : ℕ, ∀ x y : Fin 5, d x y = k → G.edist x y ≤ (k : ℕ∞) := by
    intro k
    induction k with
    | zero =>
      intro x y h0
      have hxy : x = y := (hzero x y).mp h0
      subst hxy; simp
    | succ k ih =>
      intro x y hk
      obtain ⟨z, hadj, hz⟩ := hstep_hi x y (by omega)
      have hle_z := ih z y (by omega)
      calc G.edist x y ≤ G.edist x z + G.edist z y := SimpleGraph.edist_triangle
        _ ≤ 1 + (k : ℕ∞) := by
              have h1 : G.edist x z ≤ 1 := by
                simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)
              gcongr
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]
  intro x y
  apply le_antisymm (hhi (d x y) x y rfl)
  have hfin : G.edist x y < ⊤ := lt_of_le_of_lt (hhi (d x y) x y rfl) (ENat.natCast_lt_top _)
  have hreach : G.Reachable x y := SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt hfin)
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
  rw [← hp]
  exact ENat.natCast_le_natCast.mpr (hlo p)

/-- Decidable adjacency helper for `G5`, `G5_e34`, `G5_e23`, `G5_batch`. -/
lemma G5_adj_iff (a b : Fin 5) :
    G5.Adj a b ↔ (s(a, b) = s(0, 1) ∨ s(a, b) = s(0, 3) ∨ s(a, b) = s(0, 4) ∨ s(a, b) = s(1, 2)) ∧ a ≠ b := by
  simp [G5, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]

lemma G5_e34_adj_iff (a b : Fin 5) :
    G5_e34.Adj a b ↔
      (s(a, b) = s(0, 1) ∨ s(a, b) = s(0, 3) ∨ s(a, b) = s(0, 4) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(3, 4)) ∧ a ≠ b := by
  simp only [G5_e34, DemandPrior.addEdge, SimpleGraph.sup_adj, G5_adj_iff,
    SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
  tauto

lemma G5_e23_adj_iff (a b : Fin 5) :
    G5_e23.Adj a b ↔
      (s(a, b) = s(0, 1) ∨ s(a, b) = s(0, 3) ∨ s(a, b) = s(0, 4) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3)) ∧ a ≠ b := by
  simp only [G5_e23, DemandPrior.addEdge, SimpleGraph.sup_adj, G5_adj_iff,
    SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
  tauto

lemma G5_batch_adj_iff (a b : Fin 5) :
    G5_batch.Adj a b ↔
      (s(a, b) = s(0, 1) ∨ s(a, b) = s(0, 3) ∨ s(a, b) = s(0, 4) ∨ s(a, b) = s(1, 2) ∨
        s(a, b) = s(3, 4) ∨ s(a, b) = s(2, 3)) ∧ a ≠ b := by
  simp only [G5_batch, DemandPrior.addEdges, SimpleGraph.sup_adj, G5_adj_iff,
    SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma edist_G5 (x y : Fin 5) : G5.edist x y = (dG5 x y : ℕ∞) := by
  refine edist_eq_table' dG5 ?_ ?_ ?_ x y
  · decide
  · intro a b c h; rw [G5_adj_iff] at h; revert a b c h; decide
  · intro a b h
    have hdec : ∃ z : Fin 5,
        ((s(a, z) = s(0, 1) ∨ s(a, z) = s(0, 3) ∨ s(a, z) = s(0, 4) ∨ s(a, z) = s(1, 2)) ∧ a ≠ z) ∧
        dG5 z b + 1 = dG5 a b := by revert a b h; decide
    obtain ⟨z, hz1, hz2⟩ := hdec
    exact ⟨z, (G5_adj_iff a z).mpr hz1, hz2⟩

lemma edist_G5_e34 (x y : Fin 5) : G5_e34.edist x y = (dG5_e34 x y : ℕ∞) := by
  refine edist_eq_table' dG5_e34 ?_ ?_ ?_ x y
  · decide
  · intro a b c h; rw [G5_e34_adj_iff] at h; revert a b c h; decide
  · intro a b h
    have hdec : ∃ z : Fin 5,
        ((s(a, z) = s(0, 1) ∨ s(a, z) = s(0, 3) ∨ s(a, z) = s(0, 4) ∨ s(a, z) = s(1, 2) ∨ s(a, z) = s(3, 4)) ∧ a ≠ z) ∧
        dG5_e34 z b + 1 = dG5_e34 a b := by revert a b h; decide
    obtain ⟨z, hz1, hz2⟩ := hdec
    exact ⟨z, (G5_e34_adj_iff a z).mpr hz1, hz2⟩

lemma edist_G5_e23 (x y : Fin 5) : G5_e23.edist x y = (dG5_e23 x y : ℕ∞) := by
  refine edist_eq_table' dG5_e23 ?_ ?_ ?_ x y
  · decide
  · intro a b c h; rw [G5_e23_adj_iff] at h; revert a b c h; decide
  · intro a b h
    have hdec : ∃ z : Fin 5,
        ((s(a, z) = s(0, 1) ∨ s(a, z) = s(0, 3) ∨ s(a, z) = s(0, 4) ∨ s(a, z) = s(1, 2) ∨ s(a, z) = s(2, 3)) ∧ a ≠ z) ∧
        dG5_e23 z b + 1 = dG5_e23 a b := by revert a b h; decide
    obtain ⟨z, hz1, hz2⟩ := hdec
    exact ⟨z, (G5_e23_adj_iff a z).mpr hz1, hz2⟩

lemma edist_G5_batch (x y : Fin 5) : G5_batch.edist x y = (dG5_batch x y : ℕ∞) := by
  refine edist_eq_table' dG5_batch ?_ ?_ ?_ x y
  · decide
  · intro a b c h; rw [G5_batch_adj_iff] at h; revert a b c h; decide
  · intro a b h
    have hdec : ∃ z : Fin 5,
        ((s(a, z) = s(0, 1) ∨ s(a, z) = s(0, 3) ∨ s(a, z) = s(0, 4) ∨ s(a, z) = s(1, 2) ∨
          s(a, z) = s(3, 4) ∨ s(a, z) = s(2, 3)) ∧ a ≠ z) ∧
        dG5_batch z b + 1 = dG5_batch a b := by revert a b h; decide
    obtain ⟨z, hz1, hz2⟩ := hdec
    exact ⟨z, (G5_batch_adj_iff a z).mpr hz1, hz2⟩

/-- Uniform all-pairs demand prior `P5` on `Fin 5` (`|Ω| = 10`, `π_k = 1/10`). -/
noncomputable def P5 : DemandPrior (Fin 5) where
  Ω := DemandPrior.allDistinctPairs (Fin 5)
  hΩ_nonempty := ⟨s(0, 1), by decide⟩
  hΩ_nondiag := fun k hk => (Finset.mem_filter.mp hk).2
  π := fun _ => (1 : ℝ) / 10
  hπ_pos := fun _ _ => by norm_num
  hπ_sum := by
    have hcard : (DemandPrior.allDistinctPairs (Fin 5)).card = 10 := by decide
    rw [Finset.sum_const, hcard]
    norm_num

/-- Explicit enumeration of the 10 unordered pairs of `Fin 5`. -/
lemma P5_Ω_eq :
    P5.Ω = {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(2, 3), s(2, 4), s(3, 4)} := by
  decide

/-- Exact symbolic formulas for `A_w` on `G5`, `G5 + {3,4}`, `G5 + {2,3}`, and `G5 + {{3,4},{2,3}}`. -/
lemma aggResponse_G5_all (w : ℝ → ℝ) :
    P5.aggResponse G5 w = (4 * w 1 + 4 * w 2 + 2 * w 3) / 10 ∧
    P5.aggResponse G5_e34 w = (5 * w 1 + 3 * w 2 + 2 * w 3) / 10 ∧
    P5.aggResponse G5_e23 w = (5 * w 1 + 4 * w 2 + 1 * w 3) / 10 ∧
    P5.aggResponse G5_batch w = (6 * w 1 + 4 * w 2) / 10 := by
  have hsum : ∀ (G : SimpleGraph (Fin 5)) (d : Fin 5 → Fin 5 → ℕ),
      (∀ x y, G.edist x y = (d x y : ℕ∞)) →
      P5.aggResponse G w =
        ((w (d 0 1) + w (d 0 2) + w (d 0 3) + w (d 0 4) + w (d 1 2) +
          w (d 1 3) + w (d 1 4) + w (d 2 3) + w (d 2 4) + w (d 3 4)) / 10) := by
    intro G d hd
    unfold DemandPrior.aggResponse
    rw [P5_Ω_eq]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [P5, DemandPrior.pairDist_mk, hd, evalExt_nat]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum G5 dG5 edist_G5]; simp [dG5]; ring
  · rw [hsum G5_e34 dG5_e34 edist_G5_e34]; simp [dG5_e34, dG5]; ring
  · rw [hsum G5_e23 dG5_e23 edist_G5_e23]; simp [dG5_e23, dG5]; ring
  · rw [hsum G5_batch dG5_batch edist_G5_batch]; simp [dG5_batch, dG5]; ring

/-- **Proposition `prop:batch_influence`, Strict Superadditivity** (`main.tex:856-862, 2527-2532`):
On the 5-node graph `G5` with batch `R = {{3, 4}, {2, 3}}`, for EVERY profile with `w(3) < w(2)`
(in particular `w(h) = (1 + exp(h - 2))⁻¹`),
`Γ_w(G5, R) - (Γ_w(G5, {3,4}) + Γ_w(G5, {2,3})) = (w(2) - w(3)) / 10 > 0`. -/
theorem batch_strict_superadditivity_counterexample
    {w : ℝ → ℝ} (hw : w 3 < w 2) :
    P5.repairGain G5 G5_batch w -
      (P5.repairGain G5 G5_e34 w + P5.repairGain G5 G5_e23 w) = (w 2 - w 3) / 10 ∧
    P5.repairGain G5 G5_e34 w + P5.repairGain G5 G5_e23 w < P5.repairGain G5 G5_batch w := by
  obtain ⟨h0, h1, h2, h3⟩ := aggResponse_G5_all w
  unfold DemandPrior.repairGain
  rw [h0, h1, h2, h3]
  constructor <;> linarith

/-- Helper: Taylor-series rational bounds on `Real.exp x` for `|x| ≤ 1` using Mathlib `Real.exp_bound`. -/
lemma exp_bound_n7 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720)|
      ≤ |x| ^ 7 * (8 : ℝ) / (5040 * 7) := by
  have h := Real.exp_bound hx (n := 7) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 7, x ^ m / (m.factorial : ℝ)
      = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hfac : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hfac] at h
  convert h using 2
  ring

/-- **Proposition `prop:I_counterexample`** (`main.tex:1674-1690, 2830-2838`):
On `G5` with uniform prior `P5` and `w(h) = logistic 1 2 h = (1 + exp(h - 2))⁻¹`,
restoring `e = {3, 4}` strictly increases BOTH `A_w` and `I_w`:
`A_w(G5) < A_w(G5 + {3,4})` AND `I_w(G5) < I_w(G5 + {3,4})` (zero floating point!). -/
theorem distortion_not_lyapunov_counterexample :
    let w := logistic 1 2
    P5.aggResponse G5 w < P5.aggResponse G5_e34 w ∧
    P5.normDistortion G5 w < P5.normDistortion G5_e34 w := by
  intro w
  set e := Real.exp 1
  have he_lo : (2.7182818283 : ℝ) < e := Real.exp_one_gt_d9
  have he_hi : e < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have he_pos : 0 < e := Real.exp_pos 1
  have h1e_pos : 0 < 1 + e := by linarith
  -- Exact closed forms of `w(1), w(2), w(3)` in terms of `e`:
  have hw1 : w 1 = e / (1 + e) := by
    unfold w logistic
    have : Real.exp (1 * (1 - 2)) = e⁻¹ := by
      rw [show (1 : ℝ) * (1 - 2) = -1 by norm_num, Real.exp_neg]
    rw [this]; field_simp [ne_of_gt he_pos, ne_of_gt h1e_pos]; ring
  have hw2 : w 2 = 1 / 2 := by
    unfold w logistic; norm_num
  have hw3 : w 3 = 1 / (1 + e) := by
    unfold w logistic
    rw [show (1 : ℝ) * (3 - 2) = 1 by norm_num, one_div]
  have hA_forms := aggResponse_G5_all w
  have hAG_eq : P5.aggResponse G5 w = (2 + 3 * e) / (5 * (1 + e)) := by
    rw [hA_forms.1, hw1, hw2, hw3]; field_simp [ne_of_gt h1e_pos]; ring
  have hAGe_eq : P5.aggResponse G5_e34 w = (7 + 13 * e) / (20 * (1 + e)) := by
    rw [hA_forms.2.1, hw1, hw2, hw3]; field_simp [ne_of_gt h1e_pos]; ring
  have hAG_pos : 0 < P5.aggResponse G5 w := by rw [hAG_eq]; positivity
  have hAGe_pos : 0 < P5.aggResponse G5_e34 w := by rw [hAGe_eq]; positivity
  -- Part 1: `A_w(G5) < A_w(G5 + {3,4})`.
  have hA_lt : P5.aggResponse G5 w < P5.aggResponse G5_e34 w := by
    rw [hAG_eq, hAGe_eq]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [he_lo, he_pos]
  refine ⟨hA_lt, ?_⟩
  -- Part 2: `I_w(G5) < I_w(G5 + {3,4})` follows from `T_w(G5) < T_w(G5 + {3,4})` and `ln(1 / π_min) = ln 10 > 0`.
  have hlog_pi_pos : 0 < Real.log (1 / P5.piMin) := P5.log_inv_piMin_pos (by
    have hcard : P5.Ω.card = 10 := by rw [P5_Ω_eq]; decide
    omega)
  unfold DemandPrior.normDistortion
  apply div_lt_div_of_pos_right _ hlog_pi_pos
  -- Compute exact `H_G` and `H_{Ge}` sums:
  have hH_sum : ∀ (G : SimpleGraph (Fin 5)) (d : Fin 5 → Fin 5 → ℕ),
      (∀ x y, G.edist x y = (d x y : ℕ∞)) →
      (∑ k ∈ P5.Ω, P5.π k * evalExt w (DemandPrior.pairDist G k) * Real.log (evalExt w (DemandPrior.pairDist G k)))
      = (w (d 0 1) * Real.log (w (d 0 1)) + w (d 0 2) * Real.log (w (d 0 2)) +
         w (d 0 3) * Real.log (w (d 0 3)) + w (d 0 4) * Real.log (w (d 0 4)) +
         w (d 1 2) * Real.log (w (d 1 2)) + w (d 1 3) * Real.log (w (d 1 3)) +
         w (d 1 4) * Real.log (w (d 1 4)) + w (d 2 3) * Real.log (w (d 2 3)) +
         w (d 2 4) * Real.log (w (d 2 4)) + w (d 3 4) * Real.log (w (d 3 4))) / 10 := by
    intro G d hd
    rw [P5_Ω_eq]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [P5, DemandPrior.pairDist_mk, hd, evalExt_nat]
    ring
  have hw_nn : ∀ h : ℕ∞, 0 ≤ evalExt w h := fun h => by
    cases h with | top => exact le_rfl | coe n => exact le_of_lt (logistic_pos 1 2 n)
  rw [P5.klDistortion_eq G5 w hw_nn hAG_pos,
      P5.klDistortion_eq G5_e34 w hw_nn hAGe_pos,
      hH_sum G5 dG5 edist_G5, hH_sum G5_e34 dG5_e34 edist_G5_e34]
  simp only [dG5, dG5_e34, Nat.cast_one, Nat.cast_ofNat]
  -- Rewrite `log (w 1) = 1 - log(1 + e)`, `log (w 2) = -log 2`, `log (w 3) = -log(1 + e)`:
  have hlogw1 : Real.log (w 1) = 1 - Real.log (1 + e) := by
    rw [hw1, Real.log_div (ne_of_gt he_pos) (ne_of_gt h1e_pos), Real.log_exp]
  have hlogw2 : Real.log (w 2) = -Real.log 2 := by
    rw [hw2, one_div, Real.log_inv]
  have hlogw3 : Real.log (w 3) = -Real.log (1 + e) := by
    rw [hw3, one_div, Real.log_inv]
  rw [hlogw1, hlogw2, hlogw3, hw1, hw2, hw3, hAG_eq, hAGe_eq]
  -- Now establish 3 clean rational log bounds via `exp_bound_n7`:
  -- (1) `1.3132 < log(1 + e) < 1.3133` (since `log(1 + e) = 1 + log(1 + e⁻¹)` and `0.3132 < log(1 + e⁻¹) < 0.3133`)
  have hl1e_lo : (1.3132 : ℝ) < Real.log (1 + e) := by
    rw [← Real.exp_lt_exp, Real.exp_log h1e_pos]
    have hsplit : Real.exp (1.3132 : ℝ) = e * Real.exp (0.3132 : ℝ) := by
      simp only [e, ← Real.exp_add]; norm_num
    rw [hsplit]
    have hb := exp_bound_n7 (x := (0.3132 : ℝ)) (by norm_num)
    rw [abs_le] at hb
    have hexp_hi : Real.exp (0.3132 : ℝ) < 1.36781 := by
      have h1 : |(0.3132 : ℝ)| = 0.3132 := by norm_num
      rw [h1] at hb; linarith
    nlinarith only [he_hi, hexp_hi, he_pos]
  have hl1e_hi : Real.log (1 + e) < (1.3133 : ℝ) := by
    rw [← Real.exp_lt_exp, Real.exp_log h1e_pos]
    have hsplit : Real.exp (1.3133 : ℝ) = e * Real.exp (0.3133 : ℝ) := by
      simp only [e, ← Real.exp_add]; norm_num
    rw [hsplit]
    have hb := exp_bound_n7 (x := (0.3133 : ℝ)) (by norm_num)
    rw [abs_le] at hb
    have hexp_lo : 1.36792 < Real.exp (0.3133 : ℝ) := by
      have h1 : |(0.3133 : ℝ)| = 0.3133 := by norm_num
      rw [h1] at hb; linarith
    nlinarith only [he_lo, hexp_lo, he_pos]
  -- (2) `-0.6048 < log(A_G)`
  have hlAG_lo : (-0.6048 : ℝ) < Real.log ((2 + 3 * e) / (5 * (1 + e))) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
    have hb := exp_bound_n7 (x := (-0.6048 : ℝ)) (by norm_num)
    rw [abs_le] at hb
    have hexp_hi : Real.exp (-0.6048 : ℝ) < 0.5462 := by
      have h1 : |(-0.6048 : ℝ)| = 0.6048 := by norm_num
      rw [h1] at hb; linarith
    have hAG_lo : (0.5462 : ℝ) < (2 + 3 * e) / (5 * (1 + e)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith only [he_lo]
    linarith only [hexp_hi, hAG_lo]
  -- (3) `log(A_{Ge}) < -0.5633`
  have hlAGe_hi : Real.log ((7 + 13 * e) / (20 * (1 + e))) < (-0.5633 : ℝ) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
    have hb := exp_bound_n7 (x := (-0.5633 : ℝ)) (by norm_num)
    rw [abs_le] at hb
    have hexp_lo : 0.569325 < Real.exp (-0.5633 : ℝ) := by
      have h1 : |(-0.5633 : ℝ)| = 0.5633 := by norm_num
      rw [h1] at hb; linarith
    have hAGe_hi : (7 + 13 * e) / (20 * (1 + e)) < (0.569325 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; linarith only [he_hi]
    linarith only [hexp_lo, hAGe_hi]
  -- Simplify both `H / A` quotients cleanly and conclude by `nlinarith only`!
  set l1e := Real.log (1 + e)
  set l2 := Real.log 2
  have hQ1 : ((e / (1 + e) * (1 - l1e) + 1 / 2 * -l2 + e / (1 + e) * (1 - l1e) +
      e / (1 + e) * (1 - l1e) + e / (1 + e) * (1 - l1e) + 1 / 2 * -l2 + 1 / 2 * -l2 +
      1 / (1 + e) * -l1e + 1 / (1 + e) * -l1e + 1 / 2 * -l2) / 10) / ((2 + 3 * e) / (5 * (1 + e)))
      = (4 * e - (4 * e + 2) * l1e - 2 * (1 + e) * l2) / (2 * (2 + 3 * e)) := by
    field_simp [ne_of_gt h1e_pos, show (2 + 3 * e : ℝ) ≠ 0 by positivity]
    ring
  have hQ2 : ((e / (1 + e) * (1 - l1e) + 1 / 2 * -l2 + e / (1 + e) * (1 - l1e) +
      e / (1 + e) * (1 - l1e) + e / (1 + e) * (1 - l1e) + 1 / 2 * -l2 + 1 / 2 * -l2 +
      1 / (1 + e) * -l1e + 1 / (1 + e) * -l1e + e / (1 + e) * (1 - l1e)) / 10) / ((7 + 13 * e) / (20 * (1 + e)))
      = (10 * e - (10 * e + 4) * l1e - 3 * (1 + e) * l2) / (7 + 13 * e) := by
    field_simp [ne_of_gt h1e_pos, show (7 + 13 * e : ℝ) ≠ 0 by positivity]
    ring
  rw [hQ1, hQ2]
  have h1_hi : (4 * e - (4 * e + 2) * l1e - 2 * (1 + e) * l2) / (2 * (2 + 3 * e)) < -0.5506 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [he_lo, he_hi, hl1e_lo, hl1e_hi, hlog2_lo, hlog2_hi]
  have h2_lo : -0.5081 < (10 * e - (10 * e + 4) * l1e - 3 * (1 + e) * l2) / (7 + 13 * e) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [he_lo, he_hi, hl1e_lo, hl1e_hi, hlog2_lo, hlog2_hi]
  linarith only [h1_hi, h2_lo, hlAG_lo, hlAGe_hi]

end FiveNodeCounterexample

/-! ### Part 2: Certification Delay & Optimal Summary Envelope (`thm:cert_delay`, `prop:optimal_summary`) -/

section Certification

variable {Graph Summary : Type*}

/-- **Proposition `thm:cert_delay`** (`main.tex:1731-1763`):
If `U_S` is a sound upper certificate (`∀ G ∈ 𝒢, I(G) ≤ U_S(S(G))`), then along any trajectory
with completion times `s_ℓ`:
1. First-hitting certified set ⊆ exact-satisfaction set, hence `T_I^{exact} ≤ T_I^{cert}`.
2. Persistent certified set ⊆ persistent exact-satisfaction set, hence `T̄_I^{exact} ≤ T̄_I^{cert}`. -/
theorem sound_certification_delay
    (𝒢 : Set Graph) (S : Graph → Summary) (I : Graph → ℝ) (U : Summary → ℝ)
    (hsound : ∀ G ∈ 𝒢, I G ≤ U (S G))
    (G : ℕ → Graph) (s : ℕ → ℝ) (I_tar : ℝ)
    (hs_bdd : BddBelow (Set.range s)) :
    let E_exact := {t : ℝ | ∃ ℓ : ℕ, t = s ℓ ∧ G ℓ ∈ 𝒢 ∧ I (G ℓ) ≤ I_tar}
    let E_cert  := {t : ℝ | ∃ ℓ : ℕ, t = s ℓ ∧ G ℓ ∈ 𝒢 ∧ U (S (G ℓ)) ≤ I_tar}
    let P_exact := {t : ℝ | ∃ ℓ : ℕ, t = s ℓ ∧ ∀ j ≥ ℓ, G j ∈ 𝒢 ∧ I (G j) ≤ I_tar}
    let P_cert  := {t : ℝ | ∃ ℓ : ℕ, t = s ℓ ∧ ∀ j ≥ ℓ, G j ∈ 𝒢 ∧ U (S (G j)) ≤ I_tar}
    E_cert ⊆ E_exact ∧
    (E_cert.Nonempty → sInf E_exact ≤ sInf E_cert) ∧
    P_cert ⊆ P_exact ∧
    (P_cert.Nonempty → sInf P_exact ≤ sInf P_cert) := by
  intro E_exact E_cert P_exact P_cert
  have hsubE : E_cert ⊆ E_exact := by
    rintro t ⟨ℓ, rfl, hG, hU⟩
    exact ⟨ℓ, rfl, hG, le_trans (hsound (G ℓ) hG) hU⟩
  have hsubP : P_cert ⊆ P_exact := by
    rintro t ⟨ℓ, rfl, hall⟩
    exact ⟨ℓ, rfl, fun j hj => ⟨(hall j hj).1, le_trans (hsound (G j) (hall j hj).1) (hall j hj).2⟩⟩
  have hbddE : BddBelow E_exact := hs_bdd.mono (by rintro t ⟨ℓ, rfl, _, _⟩; exact ⟨ℓ, rfl⟩)
  have hbddP : BddBelow P_exact := hs_bdd.mono (by rintro t ⟨ℓ, rfl, _⟩; exact ⟨ℓ, rfl⟩)
  exact ⟨hsubE, fun hne => csInf_le_csInf hbddE hne hsubE,
         hsubP, fun hne => csInf_le_csInf hbddP hne hsubP⟩

/-- **Proposition `prop:optimal_summary`** (`main.tex:1775-1790`):
Every sound certificate `U(s)` depending only on `S(G)` dominates the summary-conditioned
optimal envelope `U_S^*(s) = sup { I(G) : G ∈ 𝒢, S(G) = s }`. -/
theorem optimal_summary_envelope
    (𝒢 : Set Graph) (S : Graph → Summary) (I : Graph → ℝ) (U : Summary → ℝ)
    (hsound : ∀ G ∈ 𝒢, I G ≤ U (S G))
    (s : Summary) (hne : ({v : ℝ | ∃ G ∈ 𝒢, S G = s ∧ v = I G}).Nonempty) :
    sSup {v : ℝ | ∃ G ∈ 𝒢, S G = s ∧ v = I G} ≤ U s := by
  apply csSup_le hne
  rintro v ⟨G, hG, hS, rfl⟩
  simpa [hS] using hsound G hG

end Certification

/-! ### Part 3: Theorem `thm:finite_radius_cert` (`main.tex:1821-1850`) -/

namespace DemandPrior

variable {V : Type*} [DecidableEq V] (P : DemandPrior V)

/-- Short-range response `A_{≤ R}(G) = ∑_{k ∈ Ω, h_G(k) ≤ R} π_k w(h_G(k))` (`eq:short_range_stats`). -/
noncomputable def shortRangeA (G : SimpleGraph V) (w : ℝ → ℝ) (R : ℕ) : ℝ :=
  ∑ k ∈ P.Ω.filter (fun k => pairDist G k ≤ (R : ℕ∞)), P.π k * evalExt w (pairDist G k)

/-- Short-range weighted log-response `H_{≤ R}(G) = ∑_{k ∈ Ω, h_G(k) ≤ R} π_k w(h_G(k)) ln w(h_G(k))`. -/
noncomputable def shortRangeH (G : SimpleGraph V) (w : ℝ → ℝ) (R : ℕ) : ℝ :=
  ∑ k ∈ P.Ω.filter (fun k => pairDist G k ≤ (R : ℕ∞)),
    P.π k * evalExt w (pairDist G k) * Real.log (evalExt w (pairDist G k))

/-- Exact finite-radius upper certificate `U_{S_R}(S_R(G); w)` (`eq:finite_radius_cert`). -/
noncomputable def finiteRadiusCert (G : SimpleGraph V) (w : ℝ → ℝ) (R : ℕ) : ℝ :=
  (P.shortRangeH G w R / P.shortRangeA G w R - Real.log (P.shortRangeA G w R)) /
    Real.log (1 / P.piMin)

/-- Core 4-line algebraic lemma powering ALL parts of Theorem `thm:finite_radius_cert`:
If `A_0 > 0`, `A_1 ≥ 0`, `u > 0`, `H_0 ≥ A_0 ln u`, and `H_1 ≤ A_1 ln u`, then
`(H_0 + H_1) / (A_0 + A_1) - ln(A_0 + A_1) ≤ (H_0 / A_0 - ln A_0) - ln(1 + A_1 / A_0) ≤ H_0 / A_0 - ln A_0`,
with STRICT inequality whenever `A_1 > 0`! -/
lemma finite_radius_kl_key
    {A0 A1 H0 H1 u : ℝ} (hA0 : 0 < A0) (hA1 : 0 ≤ A1)
    (hH0 : A0 * Real.log u ≤ H0) (hH1 : H1 ≤ A1 * Real.log u) :
    (H0 + H1) / (A0 + A1) - Real.log (A0 + A1)
      ≤ (H0 / A0 - Real.log A0) - Real.log (1 + A1 / A0) ∧
    (H0 + H1) / (A0 + A1) - Real.log (A0 + A1) ≤ H0 / A0 - Real.log A0 ∧
    (0 < A1 → (H0 + H1) / (A0 + A1) - Real.log (A0 + A1) < H0 / A0 - Real.log A0) := by
  have hA01 : 0 < A0 + A1 := by linarith
  have hlog_ratio : Real.log (A0 + A1) - Real.log A0 = Real.log (1 + A1 / A0) := by
    rw [← Real.log_div (ne_of_gt hA01) (ne_of_gt hA0)]
    congr 1; field_simp [ne_of_gt hA0]
  have hdiff_le : (H0 + H1) / (A0 + A1) - H0 / A0 ≤ 0 := by
    have h1 : (H0 + H1) / (A0 + A1) ≤ (H0 + A1 * Real.log u) / (A0 + A1) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hA01)
    have h2 : (H0 + A1 * Real.log u) / (A0 + A1) - H0 / A0
        = A1 * (A0 * Real.log u - H0) / (A0 * (A0 + A1)) := by
      field_simp [ne_of_gt hA0, ne_of_gt hA01]; ring
    have h3 : A1 * (A0 * Real.log u - H0) / (A0 * (A0 + A1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hA1 (by linarith)) (by positivity)
    linarith
  have hbound : (H0 + H1) / (A0 + A1) - Real.log (A0 + A1)
      ≤ (H0 / A0 - Real.log A0) - Real.log (1 + A1 / A0) := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + A1 / A0) :=
    Real.log_nonneg (by have : 0 ≤ A1 / A0 := div_nonneg hA1 (le_of_lt hA0); linarith)
  refine ⟨hbound, by linarith, fun hA1_pos => ?_⟩
  have hlog_pos : 0 < Real.log (1 + A1 / A0) :=
    Real.log_pos (by have : 0 < A1 / A0 := div_pos hA1_pos hA0; linarith)
  linarith

/-- **Theorem `thm:finite_radius_cert`** (`main.tex:1821-1850`):
Let `|Ω| ≥ 2`, `W ∈ 𝒲`, and `R ≥ 1`. For every graph `G` with `A_{≤ R}(G) > 0`:
0. `I_w(G) ≤ U_{S_R}(S_R(G); w)` (`eq:finite_radius_cert`).
1. (Zero relaxation) Equality holds whenever every pair with `h_G(k) > R` is disconnected (`h_G(k) = ∞`).
2. (Horizon monotonicity & exactness) `U_{S_{R+1}}(G) ≤ U_{S_R}(G)`, and `U_{S_R}(G) = I_w(G)`
   whenever every finite pair distance is `≤ R`.
3. (Strict gap & strict certification delay) Whenever `∃ k ∈ Ω` with `R < h_G(k) < ∞`,
   `I_w(G) < U_{S_R}(G)` strictly! -/
theorem exact_finite_radius_tail_certificate
    (hcard : 2 ≤ P.Ω.card) (W : AdmissibleProfile) (G : SimpleGraph V) (R : ℕ)
    (hAR : 0 < P.shortRangeA G W.w R) :
    -- (0) Upper certificate
    P.normDistortion G W.w ≤ P.finiteRadiusCert G W.w R ∧
    -- (1) Zero analytical relaxation when all `h_G(k) > R` are disconnected
    ((∀ k ∈ P.Ω, (R : ℕ∞) < pairDist G k → pairDist G k = ⊤) →
      P.normDistortion G W.w = P.finiteRadiusCert G W.w R) ∧
    -- (2) Horizon monotonicity `U_{S_{R+1}} ≤ U_{S_R}`
    P.finiteRadiusCert G W.w (R + 1) ≤ P.finiteRadiusCert G W.w R ∧
    -- (3) Strict gap whenever at least one connected pair lies beyond `R`
    ((∃ k ∈ P.Ω, (R : ℕ∞) < pairDist G k ∧ pairDist G k < ⊤) →
      P.normDistortion G W.w < P.finiteRadiusCert G W.w R) := by
  have hlog_pi : 0 < Real.log (1 / P.piMin) := P.log_inv_piMin_pos hcard
  set u := W.w ((R + 1 : ℕ) : ℝ)
  have hu_pos : 0 < u := W.hw_pos _
  -- Split `Ω` into short-range (`≤ R`) and tail (`> R`).
  let S_le := P.Ω.filter fun k => pairDist G k ≤ (R : ℕ∞)
  let S_gt := P.Ω.filter fun k => ¬ (pairDist G k ≤ (R : ℕ∞))
  set A0 := P.shortRangeA G W.w R
  set H0 := P.shortRangeH G W.w R
  set A1 := ∑ k ∈ S_gt, P.π k * evalExt W.w (pairDist G k)
  set H1 := ∑ k ∈ S_gt, P.π k * evalExt W.w (pairDist G k) * Real.log (evalExt W.w (pairDist G k))
  have hA_split : P.aggResponse G W.w = A0 + A1 := by
    dsimp only [A0, A1, S_gt]
    unfold aggResponse shortRangeA
    exact (Finset.sum_filter_add_sum_filter_not P.Ω (fun k => pairDist G k ≤ (R : ℕ∞))
      (fun k => P.π k * evalExt W.w (pairDist G k))).symm
  have hH_split : (∑ k ∈ P.Ω, P.π k * evalExt W.w (pairDist G k) * Real.log (evalExt W.w (pairDist G k)))
      = H0 + H1 := by
    dsimp only [H0, H1, S_gt]
    unfold shortRangeH
    exact (Finset.sum_filter_add_sum_filter_not P.Ω (fun k => pairDist G k ≤ (R : ℕ∞))
      (fun k => P.π k * evalExt W.w (pairDist G k) * Real.log (evalExt W.w (pairDist G k)))).symm
  have hA1_nn : 0 ≤ A1 := Finset.sum_nonneg fun k hk =>
    mul_nonneg (P.π_nonneg (Finset.mem_filter.mp hk).1) (W.evalExt_nonneg _)
  have hA_pos : 0 < P.aggResponse G W.w := by linarith
  -- Verify `A0 * log u ≤ H0`: for `h_G(k) ≤ R`, `w(h_G(k)) ≥ w(R + 1) = u`.
  have hH0_ge : A0 * Real.log u ≤ H0 := by
    unfold A0 H0 shortRangeA shortRangeH
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkΩ := (Finset.mem_filter.mp hk).1
    have hleR : pairDist G k ≤ (R : ℕ∞) := (Finset.mem_filter.mp hk).2
    have hfin : pairDist G k < ⊤ := lt_of_le_of_lt hleR (ENat.natCast_lt_top R)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
    have hm_le : m ≤ R := ENat.natCast_le_natCast.mp (by rw [hm]; exact hleR)
    rw [← hm, evalExt_nat]
    have hw_ge : u ≤ W.w (m : ℝ) := W.hw_anti (by exact_mod_cast Nat.le_succ_of_le hm_le)
    have hlog_ge : Real.log u ≤ Real.log (W.w (m : ℝ)) := Real.log_le_log hu_pos hw_ge
    exact mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg (P.π_nonneg hkΩ) (W.w_nonneg _))
  -- Verify `H1 ≤ A1 * log u`: for `h_G(k) > R`, either `h = ⊤` (`w = 0`) or `h ≥ R + 1` (`0 < w ≤ u`).
  have hH1_le : H1 ≤ A1 * Real.log u := by
    unfold A1 H1
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkΩ := (Finset.mem_filter.mp hk).1
    have hgtR : (R : ℕ∞) < pairDist G k := lt_of_not_ge (Finset.mem_filter.mp hk).2
    cases hd : pairDist G k with
    | top => simp [evalExt_top]
    | coe m =>
      rw [hd] at hgtR
      have hm_ge : R + 1 ≤ m := ENat.natCast_lt_natCast.mp hgtR
      rw [evalExt_nat]
      have hw_le : W.w (m : ℝ) ≤ u := W.hw_anti (by exact_mod_cast hm_ge)
      have hlog_le : Real.log (W.w (m : ℝ)) ≤ Real.log u := Real.log_le_log (W.hw_pos _) hw_le
      exact mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (P.π_nonneg hkΩ) (W.w_nonneg _))
  have hkey := finite_radius_kl_key hAR hA1_nn hH0_ge hH1_le
  have hT_eq : P.klDistortion G W.w = (H0 + H1) / (A0 + A1) - Real.log (A0 + A1) := by
    rw [P.klDistortion_eq G W.w W.evalExt_nonneg hA_pos, hH_split, hA_split]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (0) `I_w(G) ≤ U_{S_R}`
    unfold normDistortion finiteRadiusCert
    rw [hT_eq]
    exact div_le_div_of_nonneg_right hkey.2.1 (le_of_lt hlog_pi)
  · -- (1) Equality when every pair with `h_G(k) > R` is disconnected
    intro hall_top
    have hA1_zero : A1 = 0 := Finset.sum_eq_zero fun k hk => by
      have hkΩ := (Finset.mem_filter.mp hk).1
      have hgt : (R : ℕ∞) < pairDist G k := lt_of_not_ge (Finset.mem_filter.mp hk).2
      rw [hall_top k hkΩ hgt, evalExt_top, mul_zero]
    have hH1_zero : H1 = 0 := Finset.sum_eq_zero fun k hk => by
      have hkΩ := (Finset.mem_filter.mp hk).1
      have hgt : (R : ℕ∞) < pairDist G k := lt_of_not_ge (Finset.mem_filter.mp hk).2
      rw [hall_top k hkΩ hgt, evalExt_top, mul_zero, zero_mul]
    unfold normDistortion finiteRadiusCert
    rw [hT_eq, hA1_zero, hH1_zero, add_zero, add_zero]
  · -- (2) Horizon monotonicity `U_{S_{R+1}} ≤ U_{S_R}`!
    let S_eq := P.Ω.filter fun k => pairDist G k = ((R + 1 : ℕ) : ℕ∞)
    have hdisj : Disjoint S_le S_eq := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have e1 : pairDist G k ≤ (R : ℕ∞) := (Finset.mem_filter.mp h1).2
      have e2 : pairDist G k = ((R + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp h2).2
      rw [e2] at e1
      have : R + 1 ≤ R := ENat.natCast_le_natCast.mp e1
      omega
    have hunion : S_le ∪ S_eq = P.Ω.filter (fun k => pairDist G k ≤ ((R + 1 : ℕ) : ℕ∞)) := by
      ext k; simp only [S_le, S_eq, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hk, hle⟩ | ⟨hk, heq⟩)
        · exact ⟨hk, le_trans hle (ENat.natCast_le_natCast.mpr (Nat.le_succ R))⟩
        · exact ⟨hk, le_of_eq heq⟩
      · rintro ⟨hk, hle⟩
        cases hd : pairDist G k with
        | top => rw [hd] at hle; exact (ENat.natCast_ne_top _ (top_unique hle)).elim
        | coe m =>
          rw [hd] at hle
          have hm : m ≤ R + 1 := ENat.natCast_le_natCast.mp hle
          rcases Nat.lt_or_eq_of_le hm with hlt | rfl
          · exact Or.inl ⟨hk, ENat.natCast_le_natCast.mpr (by omega)⟩
          · exact Or.inr ⟨hk, rfl⟩
    set A_step := ∑ k ∈ S_eq, P.π k * evalExt W.w (pairDist G k)
    set H_step := ∑ k ∈ S_eq, P.π k * evalExt W.w (pairDist G k) * Real.log (evalExt W.w (pairDist G k))
    have hA_R1 : P.shortRangeA G W.w (R + 1) = A0 + A_step := by
      dsimp only [A0, A_step]
      unfold shortRangeA
      rw [← hunion, Finset.sum_union hdisj]
    have hH_R1 : P.shortRangeH G W.w (R + 1) = H0 + H_step := by
      dsimp only [H0, H_step]
      unfold shortRangeH
      rw [← hunion, Finset.sum_union hdisj]
    have hA_step_nn : 0 ≤ A_step := Finset.sum_nonneg fun k hk =>
      mul_nonneg (P.π_nonneg (Finset.mem_filter.mp hk).1) (W.evalExt_nonneg _)
    have hH_step_eq : H_step = A_step * Real.log u := by
      unfold H_step A_step
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have heq : pairDist G k = ((R + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hk).2
      rw [heq, evalExt_nat]
    have hkey2 := finite_radius_kl_key hAR hA_step_nn hH0_ge (le_of_eq hH_step_eq)
    unfold finiteRadiusCert
    rw [hA_R1, hH_R1]
    exact div_le_div_of_nonneg_right hkey2.2.1 (le_of_lt hlog_pi)
  · -- (3) Strict inequality `I_w(G) < U_{S_R}` whenever `∃ k ∈ Ω, R < h_G(k) < ⊤`
    rintro ⟨k0, hk0, hgtR, hfin⟩
    have hA1_pos : 0 < A1 := by
      have hk0_mem : k0 ∈ S_gt := Finset.mem_filter.mpr ⟨hk0, not_le.mpr hgtR⟩
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
      have hterm_pos : 0 < P.π k0 * evalExt W.w (pairDist G k0) := by
        rw [← hm, evalExt_nat]; exact mul_pos (P.hπ_pos k0 hk0) (W.hw_pos _)
      exact Finset.sum_pos' (fun k hk =>
        mul_nonneg (P.π_nonneg (Finset.mem_filter.mp hk).1) (W.evalExt_nonneg _))
        ⟨k0, hk0_mem, hterm_pos⟩
    unfold normDistortion finiteRadiusCert
    rw [hT_eq]
    exact div_lt_div_of_pos_right (hkey.2.2 hA1_pos) hlog_pi

/-! ### Part 4: Operational Scope (`prop:no_lower_service`, `main.tex:1883-1895`) -/

/-- **Proposition `prop:no_lower_service`** (`main.tex:1883-1895`):
For any graph `G` and nonnegative response profile `w`, the simultaneous upper-envelope
condition `∀ k ξ, s_k(ξ) ≤ w(h_G(k))` is satisfied by `s_k(ξ) ≡ 0`, which achieves
aggregate realized service `S_π(ξ) = 0` regardless of how large `A_w(G)` is.
Hence the upper envelope implies no positive lower bound on `S_π(ξ)`. -/
theorem upper_envelope_no_lower_service
    {Ξ : Type*} (G : SimpleGraph V) (W : AdmissibleProfile) :
    ∃ s : Sym2 V → Ξ → ℝ,
      (∀ k ∈ P.Ω, ∀ ξ : Ξ, 0 ≤ s k ξ ∧ s k ξ ≤ evalExt W.w (pairDist G k)) ∧
      (∀ ξ : Ξ, ∑ k ∈ P.Ω, P.π k * s k ξ = 0) ∧
      (∀ ξ : Ξ, ∑ k ∈ P.Ω, P.π k * s k ξ ≤ P.aggResponse G W.w) := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
  · intro k _ _; exact ⟨le_rfl, W.evalExt_nonneg _⟩
  · intro _; simp
  · intro _
    simp only [mul_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun k hk => mul_nonneg (P.π_nonneg hk) (W.evalExt_nonneg _)

end DemandPrior

end SelfHealing
