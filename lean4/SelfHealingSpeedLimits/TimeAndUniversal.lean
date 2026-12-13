import SelfHealingSpeedLimits.Transfer

/-!
# Fundamental Recovery-Time Bounds and Profile-Universal Recovery

Formalizes Sections 6 (`sec:time`) and 7 (`sec:universal`) of `main.tex`:
- **Theorem `thm:speed_limit`**: Algorithm-independent repair-power lower bound.
- **Corollary `cor:slot`**: One-edge-per-slot lower bound.
- **Theorem `thm:proportional`**: Proportional recovery-time logarithmic lower and upper bounds.
- **Theorem `thm:worst_profile`**: Worst-profile minimax deficit identity `D_∞(G) = sup_{w ∈ 𝒲} D_w(G)`
  (proved from first principles via finite-steepness Logistic profiles).
- **Corollary `cor:uniform_recovery`**: Uniform recovery equivalence and monotonicity of `D_∞`.
- **Corollary `cor:universal_gain`**: Worst-profile action gain `sup_{w ∈ 𝒲} Γ_w(G, G') = sup_r (τ_G(r) - τ_{G'}(r))`.
- **Corollary `cor:universal_speed_limit`**: Subadditive step drop and profile-universal speed limit.
-/

namespace SelfHealing

open Finset BigOperators MeasureTheory Filter Topology SimpleGraph

namespace DemandPrior

variable {V : Type*} [DecidableEq V] (P : DemandPrior V)

/-! ### Theorem `thm:speed_limit` (`main.tex:1063-1095`) -/

/-- **Theorem `thm:speed_limit`** (`main.tex:1063-1095`):
For any schedule `(G_0, ..., G_N)` with positive step durations `c_ℓ > 0` satisfying
`V_w(G_ℓ, G_{ℓ+1}, c_ℓ) ≤ V̄` (`V̄ > 0`) for all `ℓ < N` and reaching `A_w(G_N) ≥ A_tar`,
the elapsed time satisfies `∑_{ℓ < N} c_ℓ ≥ (A_tar - A_w(G_0)) / V̄ = (D_0 - D_tar) / V̄`. -/
theorem algorithm_independent_speed_limit
    {GH : SimpleGraph V} {w : ℝ → ℝ} {N : ℕ}
    (G : ℕ → SimpleGraph V) (c : ℕ → ℝ) {A_tar Vbar : ℝ}
    (hVbar : 0 < Vbar)
    (hc_pos : ∀ ℓ < N, 0 < c ℓ)
    (hpower : ∀ ℓ < N, P.repairPower (G ℓ) (G (ℓ + 1)) w (c ℓ) ≤ Vbar)
    (hreach : A_tar ≤ P.aggResponse (G N) w) :
    (A_tar - P.aggResponse (G 0) w) / Vbar ≤ ∑ ℓ ∈ Finset.range N, c ℓ ∧
    (A_tar - P.aggResponse (G 0) w) / Vbar =
      (P.deficit GH (G 0) w - (P.aggResponse GH w - A_tar)) / Vbar := by
  have hteles : P.aggResponse (G N) w - P.aggResponse (G 0) w
      = ∑ ℓ ∈ Finset.range N, P.repairGain (G ℓ) (G (ℓ + 1)) w := by
    clear hreach hc_pos hpower
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      unfold repairGain; ring
  have hsum_le : ∑ ℓ ∈ Finset.range N, P.repairGain (G ℓ) (G (ℓ + 1)) w
      ≤ Vbar * ∑ ℓ ∈ Finset.range N, c ℓ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hlt : ℓ < N := Finset.mem_range.mp hℓ
    have hp := hpower ℓ hlt
    unfold repairPower at hp
    have hmul := (div_le_iff₀ (hc_pos ℓ hlt)).mp hp
    linarith
  constructor
  · rw [div_le_iff₀ hVbar]
    linarith
  · unfold deficit; ring

/-- Zero-power impossibility clause of Theorem `thm:speed_limit` (`main.tex:1078-1080`):
If `V_w = 0` at every step, no schedule can reach `A_tar > A_w(G_0)`. -/
theorem algorithm_independent_speed_limit_zero
    {w : ℝ → ℝ} {N : ℕ} (G : ℕ → SimpleGraph V) (c : ℕ → ℝ) {A_tar : ℝ}
    (hlt : P.aggResponse (G 0) w < A_tar)
    (hc_pos : ∀ ℓ < N, 0 < c ℓ)
    (hzero : ∀ ℓ < N, P.repairPower (G ℓ) (G (ℓ + 1)) w (c ℓ) = 0) :
    ¬ (A_tar ≤ P.aggResponse (G N) w) := by
  intro hreach
  have hconst : P.aggResponse (G N) w = P.aggResponse (G 0) w := by
    clear hreach hlt
    induction N with
    | zero => rfl
    | succ k ih =>
      have hk := ih (fun ℓ hℓ => hc_pos ℓ (Nat.lt_succ_of_lt hℓ))
        (fun ℓ hℓ => hzero ℓ (Nat.lt_succ_of_lt hℓ))
      have hz := hzero k (Nat.lt_succ_self k)
      unfold repairPower repairGain at hz
      have hne : c k ≠ 0 := ne_of_gt (hc_pos k (Nat.lt_succ_self k))
      have hdiff : P.aggResponse (G (k + 1)) w - P.aggResponse (G k) w = 0 :=
        (div_eq_zero_iff.mp hz).resolve_right hne
      linarith
  linarith

/-! ### Corollary `cor:slot` (`main.tex:1097-1114`) -/

/-- **Corollary `cor:slot`** (`main.tex:1097-1114`):
If every slot has duration `Δt > 0` and step gain `≤ Γ̄` (`Γ̄ > 0`), any target-reaching
schedule of length `N` obeys `N ≥ ⌈(A_tar - A_w(G_0)) / Γ̄⌉` and `Δt * N ≥ Δt * ⌈...⌉`. -/
theorem one_edge_per_slot_lower_bound
    {w : ℝ → ℝ} {N : ℕ} (G : ℕ → SimpleGraph V) {A_tar Γbar Δt : ℝ}
    (hΓbar : 0 < Γbar) (hΔt : 0 < Δt)
    (hgain : ∀ ℓ < N, P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ Γbar)
    (hreach : A_tar ≤ P.aggResponse (G N) w) :
    Nat.ceil ((A_tar - P.aggResponse (G 0) w) / Γbar) ≤ N ∧
    Δt * (Nat.ceil ((A_tar - P.aggResponse (G 0) w) / Γbar) : ℝ) ≤ Δt * (N : ℝ) := by
  have hbase := P.algorithm_independent_speed_limit (GH := G 0) G (fun _ => 1)
    hΓbar (fun _ _ => zero_lt_one)
    (fun ℓ hℓ => by unfold repairPower; simpa using hgain ℓ hℓ) hreach
  have hle_real : (A_tar - P.aggResponse (G 0) w) / Γbar ≤ (N : ℝ) := by
    simpa using hbase.1
  have hceil : Nat.ceil ((A_tar - P.aggResponse (G 0) w) / Γbar) ≤ N :=
    Nat.ceil_le.mpr hle_real
  refine ⟨hceil, ?_⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hceil) (le_of_lt hΔt)

/-! ### Theorem `thm:proportional` (`main.tex:1145-1185`) -/

/-- **Theorem `thm:proportional`, Lower Bound** (`main.tex:1149-1164`):
If `0 < D_tar < D_0` and `Γ_ℓ ≤ ρ_max * D_ℓ` (`0 < ρ_max < 1`) at every step `ℓ < N`,
then reaching `D_N ≤ D_tar` requires `N ≥ ⌈ln(D_0 / D_tar) / (-ln(1 - ρ_max))⌉`. -/
theorem proportional_recovery_lower_bound
    {D : ℕ → ℝ} {D_tar ρ_max : ℝ} {N : ℕ}
    (hD_tar : 0 < D_tar) (hD_lt : D_tar < D 0)
    (hρ_pos : 0 < ρ_max) (hρ_lt : ρ_max < 1)
    (hstep : ∀ ℓ < N, (1 - ρ_max) * D ℓ ≤ D (ℓ + 1))
    (hreach : D N ≤ D_tar) :
    Nat.ceil (Real.log (D 0 / D_tar) / (-Real.log (1 - ρ_max))) ≤ N := by
  have h1ρ_pos : 0 < 1 - ρ_max := by linarith
  have h1ρ_lt1 : 1 - ρ_max < 1 := by linarith
  have hlog_neg : Real.log (1 - ρ_max) < 0 := Real.log_neg h1ρ_pos h1ρ_lt1
  have hneg_log_pos : 0 < -Real.log (1 - ρ_max) := by linarith
  have hD0_pos : 0 < D 0 := lt_trans hD_tar hD_lt
  have hpow : (1 - ρ_max) ^ N * D 0 ≤ D N := by
    clear hreach
    induction N with
    | zero => simp
    | succ k ih =>
      have ih' := ih (fun ℓ hℓ => hstep ℓ (Nat.lt_succ_of_lt hℓ))
      have hk := hstep k (Nat.lt_succ_self k)
      calc (1 - ρ_max) ^ (k + 1) * D 0
          = (1 - ρ_max) * ((1 - ρ_max) ^ k * D 0) := by ring
        _ ≤ (1 - ρ_max) * D k := mul_le_mul_of_nonneg_left ih' (le_of_lt h1ρ_pos)
        _ ≤ D (k + 1) := hk
  have hle_tar : (1 - ρ_max) ^ N * D 0 ≤ D_tar := le_trans hpow hreach
  have hlog_le : Real.log ((1 - ρ_max) ^ N * D 0) ≤ Real.log D_tar :=
    Real.log_le_log (mul_pos (pow_pos h1ρ_pos N) hD0_pos) hle_tar
  rw [Real.log_mul (ne_of_gt (pow_pos h1ρ_pos N)) (ne_of_gt hD0_pos),
    Real.log_pow] at hlog_le
  have hlog_div : Real.log (D 0 / D_tar) = Real.log (D 0) - Real.log D_tar :=
    Real.log_div (ne_of_gt hD0_pos) (ne_of_gt hD_tar)
  rw [Nat.ceil_le, div_le_iff₀ hneg_log_pos, hlog_div]
  nlinarith

/-- **Theorem `thm:proportional`, Upper Bound** (`main.tex:1166-1184`):
If `0 < D_tar < D_0` and a policy achieves `D_{ℓ+1} ≤ (1 - ρ_min) * D_ℓ` with `0 < ρ_min < 1`
(respectively `ρ_min = 1`), then the target `D_N ≤ D_tar` is reached at
`N = ⌈ln(D_0 / D_tar) / (-ln(1 - ρ_min))⌉` (respectively `N = 1`). -/
theorem proportional_recovery_upper_bound
    {D : ℕ → ℝ} {D_tar ρ_min : ℝ}
    (hD_tar : 0 < D_tar) (hD_lt : D_tar < D 0)
    (hρ_pos : 0 < ρ_min) (hρ_le : ρ_min ≤ 1)
    (hstep : ∀ ℓ : ℕ, D (ℓ + 1) ≤ (1 - ρ_min) * D ℓ) :
    (ρ_min < 1 → D (Nat.ceil (Real.log (D 0 / D_tar) / (-Real.log (1 - ρ_min)))) ≤ D_tar) ∧
    (ρ_min = 1 → D 1 ≤ D_tar) := by
  have h1ρ_nn : 0 ≤ 1 - ρ_min := by linarith
  have hpow : ∀ n : ℕ, D n ≤ (1 - ρ_min) ^ n * D 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      calc D (k + 1) ≤ (1 - ρ_min) * D k := hstep k
        _ ≤ (1 - ρ_min) * ((1 - ρ_min) ^ k * D 0) := mul_le_mul_of_nonneg_left ih h1ρ_nn
        _ = (1 - ρ_min) ^ (k + 1) * D 0 := by ring
  constructor
  · intro hlt1
    have h1ρ_pos : 0 < 1 - ρ_min := by linarith
    have hneg_log_pos : 0 < -Real.log (1 - ρ_min) := by
      linarith [Real.log_neg h1ρ_pos (by linarith : 1 - ρ_min < 1)]
    have hD0_pos : 0 < D 0 := lt_trans hD_tar hD_lt
    set N := Nat.ceil (Real.log (D 0 / D_tar) / (-Real.log (1 - ρ_min)))
    have hN : Real.log (D 0 / D_tar) / (-Real.log (1 - ρ_min)) ≤ (N : ℝ) := Nat.le_ceil _
    have hmul : Real.log (D 0 / D_tar) ≤ (N : ℝ) * (-Real.log (1 - ρ_min)) :=
      (div_le_iff₀ hneg_log_pos).mp hN
    rw [Real.log_div (ne_of_gt hD0_pos) (ne_of_gt hD_tar)] at hmul
    have hlog_le : Real.log ((1 - ρ_min) ^ N * D 0) ≤ Real.log D_tar := by
      rw [Real.log_mul (ne_of_gt (pow_pos h1ρ_pos N)) (ne_of_gt hD0_pos), Real.log_pow]
      linarith
    have hexp_le : (1 - ρ_min) ^ N * D 0 ≤ D_tar :=
      (Real.log_le_log_iff (mul_pos (pow_pos h1ρ_pos N) hD0_pos) hD_tar).mp hlog_le
    exact le_trans (hpow N) hexp_le
  · intro heq1
    have h1 := hpow 1
    rw [heq1] at h1
    simp only [sub_self, pow_one, zero_mul] at h1
    linarith

/-! ### Section 7: Profile-Universal Recovery (`thm:worst_profile` .. `cor:universal_speed_limit`) -/

/-- Helper: `τ_G(r)` is constant on every unit half-open interval `[m, m + 1)` (`m : ℤ`). -/
lemma tail_eq_on_unit_interval (G : SimpleGraph V) (m : ℤ) {r : ℝ}
    (hm_le : (m : ℝ) ≤ r) (hr_lt : r < (m : ℝ) + 1) :
    P.tail G r = P.tail G (m : ℝ) := by
  unfold tail
  apply Finset.sum_congr rfl
  intro k _
  cases pairDist G k with
  | top => simp
  | coe n =>
    simp only [ltENat_nat]
    have hiff : r < (n : ℝ) ↔ (m : ℝ) < (n : ℝ) := by
      constructor
      · intro hlt; exact lt_of_le_of_lt hm_le hlt
      · intro hlt
        have hlt_int : m < (n : ℤ) := by exact_mod_cast hlt
        have hle_int : m + 1 ≤ (n : ℤ) := Int.add_one_le_iff.mpr hlt_int
        have hle_r : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hle_int
        exact lt_of_lt_of_le hr_lt hle_r
    simp [hiff]

/-- Helper: for any `G₁ ≤ G₂`, the tail drop `r ↦ τ_{G₁}(r) - τ_{G₂}(r)` is nonnegative,
bounded above by `1`, and constant on `[⌊r₀⌋, ⌊r₀⌋ + 1)`. -/
lemma tail_diff_bddAbove {G₁ G₂ : SimpleGraph V} :
    BddAbove (Set.range (fun r : ℝ => P.tail G₁ r - P.tail G₂ r)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨r, rfl⟩
  linarith [P.tail_le_one G₁ r, P.tail_nonneg G₂ r]

/-- Core minimax identity for any ordered pair `G₁ ≤ G₂`:
`sup_{w ∈ 𝒲} [A_w(G₂) - A_w(G₁)] = sup_{r ∈ ℝ} [τ_{G₁}(r) - τ_{G₂}(r)]`.
Simultaneously proves **Theorem `thm:worst_profile`** (`G₁ = G, G₂ = GH`) and
**Corollary `cor:universal_gain`** (`G₁ = G, G₂ = G^u`)! -/
theorem sup_gain_eq_sup_tail_diff
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G₁ G₂ W.w))
      = sSup (Set.range (fun r : ℝ => P.tail G₁ r - P.tail G₂ r)) := by
  have htail_ge : ∀ r : ℝ, 0 ≤ P.tail G₁ r - P.tail G₂ r := fun r => by
    have hmono := P.failure_restoration_monotonicity hle le_rfl (logisticProfile 1 0 zero_lt_one)
    linarith [hmono.2.1 r]
  have hS_bdd : BddAbove (Set.range (fun W : AdmissibleProfile => P.repairGain G₁ G₂ W.w)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨W, rfl⟩
    have hA1 : 0 ≤ P.aggResponse G₁ W.w :=
      Finset.sum_nonneg fun k hk => mul_nonneg (P.π_nonneg hk) (W.evalExt_nonneg _)
    have hA2 : P.aggResponse G₂ W.w ≤ 1 := by
      calc P.aggResponse G₂ W.w
          ≤ ∑ k ∈ P.Ω, P.π k * 1 := Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (W.evalExt_le_one _) (P.π_nonneg hk)
        _ = 1 := by simp [P.hπ_sum]
    unfold repairGain; linarith
  have hT_bdd := P.tail_diff_bddAbove (G₁ := G₁) (G₂ := G₂)
  apply le_antisymm
  · -- Upper bound: for every `W ∈ 𝒲`, `Γ_w(G₁, G₂) ≤ sup_r (τ_{G₁}(r) - τ_{G₂}(r))`.
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨W, rfl⟩
    dsimp only
    have htr := (P.exact_dynamic_distance_tail_transfer hle le_rfl W).2.1
    rw [htr]
    set M := sSup (Set.range (fun r : ℝ => P.tail G₁ r - P.tail G₂ r))
    have hint : Integrable (fun r : ℝ => (P.tail G₁ r - P.tail G₂ r) * W.q r) := by
      have hsub : (fun r => (P.tail G₁ r - P.tail G₂ r) * W.q r)
          = fun r => P.tail G₁ r * W.q r - P.tail G₂ r * W.q r := by ext r; ring
      rw [hsub]
      exact (P.tail_mul_q_integrable G₁ W).sub (P.tail_mul_q_integrable G₂ W)
    have hle_int : ∫ r : ℝ, (P.tail G₁ r - P.tail G₂ r) * W.q r
        ≤ ∫ r : ℝ, M * W.q r := by
      refine MeasureTheory.integral_mono hint (W.q_integrable.const_mul M) fun r => ?_
      exact mul_le_mul_of_nonneg_right (le_csSup hT_bdd ⟨r, rfl⟩) (W.q_nonneg r)
    rw [MeasureTheory.integral_const_mul, W.integral_q, mul_one] at hle_int
    exact hle_int
  · -- Lower bound: for every `r₀ : ℝ`, Logistic profiles centered at `θ = ⌊r₀⌋ + 1/2`
    -- approach `τ_{G₁}(r₀) - τ_{G₂}(r₀)` from below as `a → ∞`.
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨r₀, rfl⟩
    set m : ℤ := Int.floor r₀
    set θ : ℝ := (m : ℝ) + 1 / 2
    have hm_le : (m : ℝ) ≤ r₀ := Int.floor_le r₀
    have hr_lt : r₀ < (m : ℝ) + 1 := Int.lt_floor_add_one r₀
    have hval_r₀ : P.tail G₁ r₀ - P.tail G₂ r₀ = P.tail G₁ (m : ℝ) - P.tail G₂ (m : ℝ) := by
      rw [P.tail_eq_on_unit_interval G₁ m hm_le hr_lt,
          P.tail_eq_on_unit_interval G₂ m hm_le hr_lt]
    set c := P.tail G₁ (m : ℝ) - P.tail G₂ (m : ℝ)
    have hc_nn : 0 ≤ c := htail_ge (m : ℝ)
    -- For every `a > 0`, `Γ_{w_{a,θ}}(G₁, G₂) ≥ c * (w_{a,θ}(m) - w_{a,θ}(m + 1))`.
    have hlow : ∀ (a : ℝ) (ha : 0 < a),
        c * (logistic a θ (m : ℝ) - logistic a θ ((m : ℝ) + 1))
          ≤ sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G₁ G₂ W.w)) := by
      intro a ha
      let W := logisticProfile a θ ha
      have hle_sup : P.repairGain G₁ G₂ W.w
          ≤ sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G₁ G₂ W.w)) :=
        le_csSup hS_bdd ⟨W, rfl⟩
      refine le_trans ?_ hle_sup
      rw [(P.exact_dynamic_distance_tail_transfer hle le_rfl W).2.1]
      have hint : Integrable (fun r : ℝ => (P.tail G₁ r - P.tail G₂ r) * W.q r) := by
        have hsub : (fun r => (P.tail G₁ r - P.tail G₂ r) * W.q r)
            = fun r => P.tail G₁ r * W.q r - P.tail G₂ r * W.q r := by ext r; ring
        rw [hsub]
        exact (P.tail_mul_q_integrable G₁ W).sub (P.tail_mul_q_integrable G₂ W)
      -- Restrict the nonnegative integral to `Ico (m : ℝ) ((m : ℝ) + 1)`.
      have hge_sub : ∫ r in Set.Ico (m : ℝ) ((m : ℝ) + 1),
          (P.tail G₁ r - P.tail G₂ r) * W.q r
          ≤ ∫ r : ℝ, (P.tail G₁ r - P.tail G₂ r) * W.q r := by
        refine MeasureTheory.setIntegral_le_integral hint (Eventually.of_forall fun r => ?_)
        exact mul_nonneg (htail_ge r) (W.q_nonneg r)
      have hconst : ∫ r in Set.Ico (m : ℝ) ((m : ℝ) + 1),
          (P.tail G₁ r - P.tail G₂ r) * W.q r
          = c * ∫ r in Set.Ico (m : ℝ) ((m : ℝ) + 1), W.q r := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun r hr => ?_
        rw [P.tail_eq_on_unit_interval G₁ m hr.1 hr.2,
            P.tail_eq_on_unit_interval G₂ m hr.1 hr.2]
      have hint_Ico : ∫ r in Set.Ico (m : ℝ) ((m : ℝ) + 1), W.q r
          = logistic a θ (m : ℝ) - logistic a θ ((m : ℝ) + 1) := by
        rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r => -W.w r) (f' := W.q) (a := (m : ℝ)) (b := (m : ℝ) + 1)
          (fun x _ => (W.hw_deriv x).neg)
          (W.q_integrable.intervalIntegrable)
        change ∫ x in (m : ℝ)..((m : ℝ) + 1), W.q x = _
        rw [hftc]
        change -logistic a θ ((m : ℝ) + 1) - -logistic a θ (m : ℝ) = _
        ring
      rw [hconst, hint_Ico] at hge_sub
      exact hge_sub
    -- Take `a → +∞`: `logistic a θ m → 1` and `logistic a θ (m + 1) → 0`.
    have htend : Tendsto (fun a : ℝ => c * (logistic a θ (m : ℝ) - logistic a θ ((m : ℝ) + 1)))
        atTop (nhds c) := by
      have h1 : Tendsto (fun a : ℝ => logistic a θ (m : ℝ)) atTop (nhds 1) := by
        unfold logistic
        have hmul : Tendsto (fun a : ℝ => a * ((m : ℝ) - θ)) atTop atBot := by
          have hneg : (m : ℝ) - θ < 0 := by simp only [θ]; linarith
          simpa [mul_comm] using Tendsto.const_mul_atTop_of_neg hneg tendsto_id
        have hexp : Tendsto (fun a : ℝ => Real.exp (a * ((m : ℝ) - θ))) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp hmul
        simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.add hexp).inv₀ (by norm_num)
      have h2 : Tendsto (fun a : ℝ => logistic a θ ((m : ℝ) + 1)) atTop (nhds 0) := by
        unfold logistic
        have hmul : Tendsto (fun a : ℝ => a * (((m : ℝ) + 1) - θ)) atTop atTop := by
          have hpos : 0 < ((m : ℝ) + 1) - θ := by simp only [θ]; linarith
          simpa [mul_comm] using Tendsto.const_mul_atTop hpos tendsto_id
        have hexp : Tendsto (fun a : ℝ => Real.exp (a * (((m : ℝ) + 1) - θ))) atTop atTop :=
          Real.tendsto_exp_atTop.comp hmul
        exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hexp)
      simpa using (h1.sub h2).const_mul c
    dsimp only
    rw [hval_r₀]
    exact le_of_tendsto htend (eventually_gt_atTop 0 |>.mono hlow)

/-- **Theorem `thm:worst_profile`** (`main.tex:1214-1226`):
`D_∞(G) = sup_{w ∈ 𝒲} [A_w(G^H) - A_w(G)]`. -/
theorem worst_profile_deficit_identity
    {G GH : SimpleGraph V} (hle : G ≤ GH) :
    P.univDeficit GH G =
      sSup (Set.range (fun W : AdmissibleProfile => P.deficit GH G W.w)) := by
  unfold univDeficit tailDeficit deficit
  exact (P.sup_gain_eq_sup_tail_diff hle).symm

/-- **Corollary `cor:uniform_recovery`** (`main.tex:1230-1242`):
`D_∞(G) ≤ ε` iff `D_w(G) ≤ ε` for every `w ∈ 𝒲`, and `D_∞(G') ≤ D_∞(G)` for `G ≤ G' ≤ GH`. -/
theorem uniform_recovery_equivalence
    {G G' GH : SimpleGraph V} (hGG' : G ≤ G') (hG'H : G' ≤ GH) (ε : ℝ) :
    (P.univDeficit GH G ≤ ε ↔ ∀ W : AdmissibleProfile, P.deficit GH G W.w ≤ ε) ∧
    P.univDeficit GH G' ≤ P.univDeficit GH G := by
  have hGH : G ≤ GH := le_trans hGG' hG'H
  have hbdd : BddAbove (Set.range (fun W : AdmissibleProfile => P.deficit GH G W.w)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨W, rfl⟩
    have hA1 : 0 ≤ P.aggResponse G W.w :=
      Finset.sum_nonneg fun k hk => mul_nonneg (P.π_nonneg hk) (W.evalExt_nonneg _)
    have hA2 : P.aggResponse GH W.w ≤ 1 := by
      calc P.aggResponse GH W.w
          ≤ ∑ k ∈ P.Ω, P.π k * 1 := Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (W.evalExt_le_one _) (P.π_nonneg hk)
        _ = 1 := by simp [P.hπ_sum]
    unfold deficit; linarith
  constructor
  · rw [P.worst_profile_deficit_identity hGH]
    constructor
    · intro hle W
      exact le_trans (le_csSup hbdd ⟨W, rfl⟩) hle
    · intro hall
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨W, rfl⟩
      exact hall W
  · unfold univDeficit tailDeficit
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨r, rfl⟩
    have hmono := P.failure_restoration_monotonicity hGG' hG'H (logisticProfile 1 0 zero_lt_one)
    have hle_r : P.tail G' r - P.tail GH r ≤ P.tail G r - P.tail GH r := by
      linarith [hmono.2.1 r]
    exact le_trans hle_r (le_csSup P.tail_diff_bddAbove ⟨r, rfl⟩)

/-- **Corollary `cor:universal_gain`** (`main.tex:1259-1268`):
`sup_{w ∈ 𝒲} Γ_w(G, G^u) = sup_{r ∈ ℝ} [τ_G(r) - τ_{G^u}(r)]`. -/
theorem worst_profile_action_gain
    {G Gu : SimpleGraph V} (hle : G ≤ Gu) :
    sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G Gu W.w))
      = sSup (Set.range (fun r : ℝ => P.tail G r - P.tail Gu r)) :=
  P.sup_gain_eq_sup_tail_diff hle

/-- **Corollary `cor:universal_speed_limit`** (`main.tex:1280-1293`):
One-step subadditive drop `D_∞(G) - D_∞(G^u) ≤ sup_r [τ_G(r) - τ_{G^u}(r)]` and telescoping
profile-universal recovery-time lower bound `s_N ≥ (D_∞(G_0) - ε) / V̄_∞`. -/
theorem profile_universal_speed_limit
    {GH : SimpleGraph V} {N : ℕ} (G : ℕ → SimpleGraph V) (c : ℕ → ℝ) {ε Vbar_inf : ℝ}
    (hVbar : 0 < Vbar_inf)
    (hmono : ∀ ℓ < N, G ℓ ≤ G (ℓ + 1))
    (hH : ∀ ℓ ≤ N, G ℓ ≤ GH)
    (hc_pos : ∀ ℓ < N, 0 < c ℓ)
    (hpower : ∀ ℓ < N,
      sSup (Set.range (fun r : ℝ => P.tail (G ℓ) r - P.tail (G (ℓ + 1)) r)) / c ℓ ≤ Vbar_inf)
    (hreach : P.univDeficit GH (G N) ≤ ε) :
    (P.univDeficit GH (G 0) - ε) / Vbar_inf ≤ ∑ ℓ ∈ Finset.range N, c ℓ := by
  have hstep_drop : ∀ ℓ < N,
      P.univDeficit GH (G ℓ) - P.univDeficit GH (G (ℓ + 1))
        ≤ sSup (Set.range (fun r : ℝ => P.tail (G ℓ) r - P.tail (G (ℓ + 1)) r)) := by
    intro ℓ hℓ
    unfold univDeficit tailDeficit
    set S_next := sSup (Set.range (fun r : ℝ => P.tail (G (ℓ + 1)) r - P.tail GH r))
    set S_diff := sSup (Set.range (fun r : ℝ => P.tail (G ℓ) r - P.tail (G (ℓ + 1)) r))
    have hle_sum : sSup (Set.range (fun r : ℝ => P.tail (G ℓ) r - P.tail GH r))
        ≤ S_next + S_diff := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨r, rfl⟩
      have h1 : P.tail (G (ℓ + 1)) r - P.tail GH r ≤ S_next :=
        le_csSup P.tail_diff_bddAbove ⟨r, rfl⟩
      have h2 : P.tail (G ℓ) r - P.tail (G (ℓ + 1)) r ≤ S_diff :=
        le_csSup P.tail_diff_bddAbove ⟨r, rfl⟩
      linarith
    linarith
  have hteles : P.univDeficit GH (G 0) - P.univDeficit GH (G N)
      = ∑ ℓ ∈ Finset.range N, (P.univDeficit GH (G ℓ) - P.univDeficit GH (G (ℓ + 1))) := by
    clear hreach hstep_drop hmono hH hc_pos hpower
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  have hsum_le : ∑ ℓ ∈ Finset.range N, (P.univDeficit GH (G ℓ) - P.univDeficit GH (G (ℓ + 1)))
      ≤ Vbar_inf * ∑ ℓ ∈ Finset.range N, c ℓ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hlt : ℓ < N := Finset.mem_range.mp hℓ
    have hd := hstep_drop ℓ hlt
    have hp := (div_le_iff₀ (hc_pos ℓ hlt)).mp (hpower ℓ hlt)
    linarith
  rw [div_le_iff₀ hVbar]
  linarith

end DemandPrior

end SelfHealing
