import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Core Model for Self-Healing Speed Limits

Formalizes Section 3 (`sec:model`) of
*Fundamental Speed Limits of Network Self-Healing: Topology, Pair Influence, and Repair Power*:
- Admissible monotone response profiles `w ∈ 𝒲` (Definition `def:W`) and Logistic profiles `w_{a,θ}`
- Extended evaluation `w(∞) = 0` on `ℕ∞`
- Fixed endpoint pair population `Ω`, demand prior `π`, extended graph distance `h_G(k) ∈ ℕ∞`
- Extended distance tail `τ_G^(π)(r)`, aggregate response `A_w(G)`, deficit `D_w(G)`,
  tail deficit `δ_G(r)`, repair gain `Γ_w(G, u)`, repair power `V_w(G, u)`
- Response share `p_k`, KL divergence `T_w(G)`, and normalized distortion `I_w(G)`
- Discrete sensitivity `L_w = sup_{m ≥ 0} (w(m) - w(m+1))`
-/

namespace SelfHealing

open Finset BigOperators MeasureTheory Filter Topology SimpleGraph

/-! ### Extended evaluation and admissible response profiles (`def:W`) -/

/-- Predicate `r < h` for real `r : ℝ` and extended distance `h : ℕ∞` (always true for `h = ⊤`). -/
def ltENat (r : ℝ) : ℕ∞ → Prop
  | (n : ℕ) => r < (n : ℝ)
  | ⊤ => True

@[simp] lemma ltENat_nat (r : ℝ) (n : ℕ) : ltENat r (n : ℕ) ↔ r < (n : ℝ) := Iff.rfl
@[simp] lemma ltENat_top (r : ℝ) : ltENat r ⊤ ↔ True := Iff.rfl

noncomputable instance (r : ℝ) (h : ℕ∞) : Decidable (ltENat r h) := by
  cases h with
  | top => exact isTrue trivial
  | coe n => exact inferInstanceAs (Decidable (r < (n : ℝ)))

lemma ltENat_mono {r : ℝ} {h₁ h₂ : ℕ∞} (hle : h₁ ≤ h₂) (h : ltENat r h₁) : ltENat r h₂ := by
  cases h₂ with
  | top => trivial
  | coe n₂ =>
    cases h₁ with
    | top => exact (ENat.natCast_ne_top n₂ (top_unique hle)).elim
    | coe n₁ =>
      have hn : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast ENat.natCast_le_natCast.mp hle
      exact lt_of_lt_of_le h hn

lemma ltENat_anti_left {r₁ r₂ : ℝ} {h : ℕ∞} (hle : r₁ ≤ r₂) (hr : ltENat r₂ h) : ltENat r₁ h := by
  cases h with
  | top => trivial
  | coe n => exact lt_of_le_of_lt hle hr

/-- Extended evaluation of a response profile `w : ℝ → ℝ` on `ℕ∞`, setting `w(∞) = 0`. -/
noncomputable def evalExt (w : ℝ → ℝ) : ℕ∞ → ℝ
  | (n : ℕ) => w (n : ℝ)
  | ⊤ => 0

@[simp] lemma evalExt_nat (w : ℝ → ℝ) (n : ℕ) : evalExt w (n : ℕ) = w (n : ℝ) := rfl
@[simp] lemma evalExt_top (w : ℝ → ℝ) : evalExt w ⊤ = 0 := rfl

lemma evalExt_antitone {w : ℝ → ℝ} (hw_anti : Antitone w) (hw_nonneg : ∀ r, 0 ≤ w r) :
    Antitone (evalExt w) := by
  intro a b hab
  cases a with
  | top =>
    have hb : b = ⊤ := top_unique hab
    subst hb; exact le_rfl
  | coe m =>
    cases b with
    | top => exact hw_nonneg (m : ℝ)
    | coe n =>
      have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast ENat.natCast_le_natCast.mp hab
      exact hw_anti hmn

/-- An admissible smooth monotone response profile `w ∈ 𝒲` (Definition `def:W`). -/
structure AdmissibleProfile where
  w : ℝ → ℝ
  w' : ℝ → ℝ
  hw_pos : ∀ r, 0 < w r
  hw_lt_one : ∀ r, w r < 1
  hw_anti : Antitone w
  hw_deriv : ∀ r, HasDerivAt w (w' r) r
  hw_bot : Tendsto w atBot (nhds 1)
  hw_top : Tendsto w atTop (nhds 0)
  hw'_int : Integrable w'

namespace AdmissibleProfile

variable (W : AdmissibleProfile)

lemma w_le_one (r : ℝ) : W.w r ≤ 1 := le_of_lt (W.hw_lt_one r)
lemma w_nonneg (r : ℝ) : 0 ≤ W.w r := le_of_lt (W.hw_pos r)

lemma evalExt_nonneg (h : ℕ∞) : 0 ≤ evalExt W.w h := by
  cases h with
  | top => exact le_rfl
  | coe n => exact W.w_nonneg n

lemma evalExt_le_one (h : ℕ∞) : evalExt W.w h ≤ 1 := by
  cases h with
  | top => norm_num
  | coe n => exact W.w_le_one n

lemma evalExt_anti : Antitone (evalExt W.w) :=
  evalExt_antitone W.hw_anti W.w_nonneg

lemma continuous : Continuous W.w :=
  continuous_iff_continuousAt.mpr (fun r => (W.hw_deriv r).continuousAt)

/-- Response-sensitivity kernel `q_w(r) = -w'(r) ≥ 0`. -/
def q (r : ℝ) : ℝ := -W.w' r

lemma q_nonneg (r : ℝ) : 0 ≤ W.q r := by
  unfold q
  have hle : W.w' r ≤ 0 := by
    rw [← (W.hw_deriv r).deriv]
    exact W.hw_anti.deriv_nonpos
  linarith

lemma q_integrable : Integrable W.q := W.hw'_int.neg

/-- `∫_{(-∞, h]} q_w(r) dr = 1 - w(h)` for every finite `h : ℝ`. -/
theorem integral_Iic_q (h : ℝ) : ∫ r in Set.Iic h, W.q r = 1 - W.w h := by
  have hint : IntegrableOn W.q (Set.Iic h) := W.q_integrable.integrableOn
  have hbot : Tendsto (fun r => -W.w r) atBot (nhds (-1)) := W.hw_bot.neg
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
    (f := fun r => -W.w r) (f' := W.q) (a := h)
    (fun x _ => (W.hw_deriv x).neg) hint hbot
  linarith

/-- `∫_{(-∞, ∞)} q_w(r) dr = 1` (Eq. `eq:qw`). -/
theorem integral_q : ∫ r : ℝ, W.q r = 1 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun r => -W.w r) (W.q x) x :=
    fun x => (W.hw_deriv x).neg
  have hbot : Tendsto (fun r => -W.w r) atBot (nhds (-1)) := W.hw_bot.neg
  have htop : Tendsto (fun r => -W.w r) atTop (nhds 0) := by simpa using W.hw_top.neg
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv W.q_integrable hbot htop
  linarith

/-- Extended fundamental theorem: `1 - evalExt W.w h = ∫ r, 1_{r < h} * q_w(r)`. -/
theorem one_sub_evalExt_eq_integral (h : ℕ∞) :
    1 - evalExt W.w h = ∫ r : ℝ, (if ltENat r h then W.q r else 0) := by
  cases h with
  | top =>
    simp only [evalExt_top, sub_zero, ltENat_top, ↓reduceIte]
    exact W.integral_q.symm
  | coe n =>
    simp only [evalExt_nat, ltENat_nat]
    have hfun : (fun r : ℝ => if r < (n : ℝ) then W.q r else 0)
        = Set.indicator (Set.Iio (n : ℝ)) W.q := by
      ext r
      by_cases hr : r < (n : ℝ)
      · simp [hr]
      · simp [hr]
    rw [hfun, MeasureTheory.integral_indicator measurableSet_Iio,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic,
      W.integral_Iic_q (n : ℝ)]

end AdmissibleProfile

/-! ### Logistic profiles `w_{a,θ} ∈ 𝒲` (Eq. `eq:logistic`) -/

noncomputable def logistic (a θ r : ℝ) : ℝ := (1 + Real.exp (a * (r - θ)))⁻¹

lemma logistic_pos (a θ r : ℝ) : 0 < logistic a θ r := by
  unfold logistic; positivity

lemma logistic_lt_one (a θ r : ℝ) : logistic a θ r < 1 := by
  unfold logistic
  rw [inv_lt_one_iff₀]
  right; linarith [Real.exp_pos (a * (r - θ))]

lemma logistic_antitone {a : ℝ} (ha : 0 < a) (θ : ℝ) : Antitone (logistic a θ) := by
  intro r₁ r₂ hle
  unfold logistic
  have h1 : 0 < 1 + Real.exp (a * (r₁ - θ)) := by positivity
  have h2 : 1 + Real.exp (a * (r₁ - θ)) ≤ 1 + Real.exp (a * (r₂ - θ)) := by
    gcongr
  exact inv_anti₀ h1 h2

lemma hasDerivAt_logistic (a θ r : ℝ) :
    HasDerivAt (logistic a θ) (-a * logistic a θ r * (1 - logistic a θ r)) r := by
  unfold logistic
  have hlin : HasDerivAt (fun x => a * (x - θ)) a r := by
    simpa using ((hasDerivAt_id r).sub_const θ).const_mul a
  have hexp : HasDerivAt (fun x => Real.exp (a * (x - θ))) (Real.exp (a * (r - θ)) * a) r :=
    hlin.exp
  have hden : HasDerivAt (fun x => 1 + Real.exp (a * (x - θ))) (Real.exp (a * (r - θ)) * a) r :=
    hexp.const_add 1
  have hne : 1 + Real.exp (a * (r - θ)) ≠ 0 := by positivity
  have hinv := hden.inv hne
  convert hinv using 1
  field_simp [hne]
  ring

lemma logistic_deriv_bound {a : ℝ} (ha : 0 < a) (θ r : ℝ) :
    logistic a θ r * (1 - logistic a θ r) ≤ Real.exp (-a * |r - θ|) := by
  unfold logistic
  set e := Real.exp (a * (r - θ))
  have he_pos : 0 < e := Real.exp_pos _
  have h1e_pos : 0 < 1 + e := by positivity
  have hsimp : (1 + e)⁻¹ * (1 - (1 + e)⁻¹) = e / (1 + e) ^ 2 := by
    field_simp [ne_of_gt h1e_pos]; ring
  rw [hsimp]
  by_cases hge : 0 ≤ r - θ
  · rw [abs_of_nonneg hge]
    have hsq : e ^ 2 ≤ (1 + e) ^ 2 := by nlinarith
    have hdiv : e / (1 + e) ^ 2 ≤ e / e ^ 2 :=
      div_le_div_of_nonneg_left (le_of_lt he_pos) (by positivity) hsq
    have heq : e / e ^ 2 = Real.exp (-a * (r - θ)) := by
      have h1 : e / e ^ 2 = e⁻¹ := by field_simp [ne_of_gt he_pos]
      rw [h1, ← Real.exp_neg]; congr 1; ring
    linarith
  · push_neg at hge
    rw [abs_of_neg hge]
    have hsq : 1 ≤ (1 + e) ^ 2 := by nlinarith
    have hdiv : e / (1 + e) ^ 2 ≤ e / 1 :=
      div_le_div_of_nonneg_left (le_of_lt he_pos) zero_lt_one hsq
    have heq : e = Real.exp (-a * -(r - θ)) := by
      simp only [e]; congr 1; ring
    linarith

lemma integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Integrable (fun r : ℝ => Real.exp (-a * |r - θ|)) := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 ha
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (-a * (-x))) (Set.Iio 0) := by
    have h := hpos.comp_neg
    simpa [Set.neg_Ioi] using h
  have habs_zero : Integrable (fun x : ℝ => Real.exp (-a * |x|)) := by
    have hIci : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Set.Ici 0) := by
      have h1 : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ici 0) :=
        (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hpos
      exact h1.congr_fun (fun x hx => by simp [abs_of_nonneg (Set.mem_Ici.mp hx)]) measurableSet_Ici
    have hIio : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Set.Iio 0) :=
      hneg.congr_fun (fun x hx => by simp [abs_of_neg (Set.mem_Iio.mp hx)]) measurableSet_Iio
    have hunion := hIio.union hIci
    simpa [Set.Iio_union_Ici] using hunion
  exact habs_zero.comp_sub_right θ

/-- Logistic profile `w_{a,θ}` belongs to `AdmissibleProfile` for every `a > 0`, `θ ∈ ℝ`. -/
noncomputable def logisticProfile (a θ : ℝ) (ha : 0 < a) : AdmissibleProfile where
  w := logistic a θ
  w' := fun r => -a * logistic a θ r * (1 - logistic a θ r)
  hw_pos := logistic_pos a θ
  hw_lt_one := logistic_lt_one a θ
  hw_anti := logistic_antitone ha θ
  hw_deriv := hasDerivAt_logistic a θ
  hw_bot := by
    unfold logistic
    have hlin : Tendsto (fun r => a * (r - θ)) atBot atBot :=
      Tendsto.const_mul_atBot ha (tendsto_id.atBot_add (tendsto_const_nhds (x := -θ)))
    have hexp : Tendsto (fun r => Real.exp (a * (r - θ))) atBot (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    have hadd : Tendsto (fun r => 1 + Real.exp (a * (r - θ))) atBot (nhds (1 + 0)) :=
      tendsto_const_nhds.add hexp
    simpa using hadd.inv₀ (by norm_num)
  hw_top := by
    unfold logistic
    have hlin : Tendsto (fun r => a * (r - θ)) atTop atTop :=
      Tendsto.const_mul_atTop ha (tendsto_id.atTop_add (tendsto_const_nhds (x := -θ)))
    have hexp : Tendsto (fun r => Real.exp (a * (r - θ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp hlin
    have hadd : Tendsto (fun r => 1 + Real.exp (a * (r - θ))) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 hexp
    exact tendsto_inv_atTop_zero.comp hadd
  hw'_int := by
    have hdom_int : Integrable (fun r : ℝ => a * Real.exp (-a * |r - θ|)) :=
      (integrable_exp_neg_abs ha θ).const_mul a
    have hcont : Continuous (fun r => -a * logistic a θ r * (1 - logistic a θ r)) := by
      have hlogc : Continuous (logistic a θ) :=
        continuous_iff_continuousAt.mpr (fun r => (hasDerivAt_logistic a θ r).continuousAt)
      exact (continuous_const.mul hlogc).mul (continuous_const.sub hlogc)
    refine hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs]
    have hnonneg : 0 ≤ a * (logistic a θ r * (1 - logistic a θ r)) :=
      mul_nonneg (le_of_lt ha) (mul_nonneg (le_of_lt (logistic_pos a θ r))
        (by linarith [logistic_lt_one a θ r]))
    have hrew : -a * logistic a θ r * (1 - logistic a θ r)
        = -(a * (logistic a θ r * (1 - logistic a θ r))) := by ring
    rw [hrew, abs_neg, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left (logistic_deriv_bound ha θ r) (le_of_lt ha)

noncomputable instance : Nonempty AdmissibleProfile := ⟨logisticProfile 1 0 zero_lt_one⟩

/-! ### Discrete sensitivity `L_w` (Eq. `eq:Lw`) -/

/-- Discrete sensitivity `L_w = sup_{m ≥ 0} [w(m) - w(m+1)]`. -/
noncomputable def discreteLip (w : ℕ → ℝ) : ℝ :=
  sSup (Set.range (fun m : ℕ => w m - w (m + 1)))

lemma discreteLip_bddAbove {w : ℕ → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_le1 : ∀ m, w m ≤ 1) :
    BddAbove (Set.range (fun m : ℕ => w m - w (m + 1))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  linarith [hw_nonneg (m + 1), hw_le1 m]

lemma discreteLip_nonneg {w : ℕ → ℝ} (hw_anti : Antitone w)
    (hw_nonneg : ∀ m, 0 ≤ w m) (hw_le1 : ∀ m, w m ≤ 1) :
    0 ≤ discreteLip w := by
  have h0 : 0 ≤ w 0 - w 1 := sub_nonneg.mpr (hw_anti (Nat.zero_le 1))
  exact le_trans h0 (le_csSup (discreteLip_bddAbove hw_nonneg hw_le1) ⟨0, rfl⟩)

lemma sub_le_discreteLip_mul {w : ℕ → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_le1 : ∀ m, w m ≤ 1)
    {a b : ℕ} (hab : a ≤ b) :
    w a - w b ≤ discreteLip w * ((b - a : ℕ) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep : w (a + k) - w (a + k + 1) ≤ discreteLip w :=
      le_csSup (discreteLip_bddAbove hw_nonneg hw_le1) ⟨a + k, rfl⟩
    push_cast
    have hsplit : w a - w (a + (k + 1)) = (w a - w (a + k)) + (w (a + k) - w (a + k + 1)) := by
      rw [← add_assoc]; ring
    rw [hsplit]
    linarith [ih (Nat.le_add_right a k)]

/-! ### Network pair population, prior, extended distances, tail, and aggregate response -/

/-- A fixed declared pair population `Ω` of distinct unordered pairs and strictly positive
probability prior `π` on `Ω`. -/
structure DemandPrior (V : Type*) [DecidableEq V] where
  Ω : Finset (Sym2 V)
  hΩ_nonempty : Ω.Nonempty
  hΩ_nondiag : ∀ k ∈ Ω, ¬ k.IsDiag
  π : Sym2 V → ℝ
  hπ_pos : ∀ k ∈ Ω, 0 < π k
  hπ_sum : ∑ k ∈ Ω, π k = 1

namespace DemandPrior

variable {V : Type*} [DecidableEq V] (P : DemandPrior V)

lemma π_nonneg {k : Sym2 V} (hk : k ∈ P.Ω) : 0 ≤ P.π k := le_of_lt (P.hπ_pos k hk)

/-- Extended shortest-path distance `h_G(k) ∈ ℕ∞` for an unordered pair `k = {x, y}`. -/
noncomputable def pairDist (G : SimpleGraph V) (k : Sym2 V) : ℕ∞ :=
  Sym2.lift ⟨G.edist, fun _ _ => G.edist_comm⟩ k

omit [DecidableEq V] in
@[simp] lemma pairDist_mk (G : SimpleGraph V) (x y : V) :
    pairDist G s(x, y) = G.edist x y := rfl

lemma pairDist_pos_of_mem (G : SimpleGraph V) {k : Sym2 V} (hk : k ∈ P.Ω) :
    (1 : ℕ∞) ≤ pairDist G k := by
  induction k using Sym2.ind with
  | _ x y =>
    have hne : x ≠ y := by
      intro hxy; subst hxy
      exact P.hΩ_nondiag s(x, x) hk (by simp)
    simp only [pairDist_mk]
    by_contra hlt
    push Not at hlt
    have h0 : G.edist x y = 0 := Order.lt_one_iff.mp hlt
    exact hne (SimpleGraph.edist_eq_zero_iff.mp h0)

/-- Extended prior-weighted distance tail `τ_G^(π)(r) = P_{k ~ π}(h_G(k) > r)` (Eq. `eq:tail`). -/
noncomputable def tail (G : SimpleGraph V) (r : ℝ) : ℝ :=
  ∑ k ∈ P.Ω, if ltENat r (pairDist G k) then P.π k else 0

lemma tail_nonneg (G : SimpleGraph V) (r : ℝ) : 0 ≤ P.tail G r := by
  unfold tail
  exact Finset.sum_nonneg fun k hk => by split_ifs <;> [exact P.π_nonneg hk; exact le_rfl]

lemma tail_le_one (G : SimpleGraph V) (r : ℝ) : P.tail G r ≤ 1 := by
  unfold tail
  calc ∑ k ∈ P.Ω, (if ltENat r (pairDist G k) then P.π k else 0)
      ≤ ∑ k ∈ P.Ω, P.π k := Finset.sum_le_sum fun k hk => by
        split_ifs; exact le_rfl; exact P.π_nonneg hk
    _ = 1 := P.hπ_sum

/-- Aggregate topology-conditioned response `A_w(G) = ∑_{k ∈ Ω} π_k w(h_G(k))` (Eq. `eq:A`). -/
noncomputable def aggResponse (G : SimpleGraph V) (w : ℝ → ℝ) : ℝ :=
  ∑ k ∈ P.Ω, P.π k * evalExt w (pairDist G k)

/-- Response deficit `D_w(G) = A_w(G^H) - A_w(G)` (Eq. `eq:D`). -/
noncomputable def deficit (GH G : SimpleGraph V) (w : ℝ → ℝ) : ℝ :=
  P.aggResponse GH w - P.aggResponse G w

/-- Tail deficit `δ_G(r) = τ_G(r) - τ_H(r)` (Eq. `eq:delta`). -/
noncomputable def tailDeficit (GH G : SimpleGraph V) (r : ℝ) : ℝ :=
  P.tail G r - P.tail GH r

/-- Repair gain `Γ_w(G, G') = A_w(G') - A_w(G)` (Eq. `eq:power`). -/
noncomputable def repairGain (G G' : SimpleGraph V) (w : ℝ → ℝ) : ℝ :=
  P.aggResponse G' w - P.aggResponse G w

/-- Repair power `V_w(G, G', c) = Γ_w(G, G') / c` (Eq. `eq:power`). -/
noncomputable def repairPower (G G' : SimpleGraph V) (w : ℝ → ℝ) (c : ℝ) : ℝ :=
  P.repairGain G G' w / c

/-- Universal tail deficit `D_∞(G) = sup_{r ∈ ℝ} δ_G(r)` (Eq. `eq:Dinf`). -/
noncomputable def univDeficit (GH G : SimpleGraph V) : ℝ :=
  sSup (Set.range (P.tailDeficit GH G))

/-- Minimum prior mass `π_min = min_{k ∈ Ω} π_k`. -/
noncomputable def piMin : ℝ := P.Ω.inf' P.hΩ_nonempty P.π

lemma piMin_pos : 0 < P.piMin := by
  unfold piMin
  rw [Finset.lt_inf'_iff]
  exact P.hπ_pos

lemma piMin_le {k : Sym2 V} (hk : k ∈ P.Ω) : P.piMin ≤ P.π k :=
  Finset.inf'_le _ hk

lemma piMin_lt_one (hcard : 2 ≤ P.Ω.card) : P.piMin < 1 := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.Ω.card)
  have hsum : P.π k₁ + P.π k₂ ≤ ∑ k ∈ P.Ω, P.π k := by
    have hsub : ({k₁, k₂} : Finset (Sym2 V)) ⊆ P.Ω := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc P.π k₁ + P.π k₂ = ∑ k ∈ ({k₁, k₂} : Finset (Sym2 V)), P.π k := by
            rw [Finset.sum_pair hne]
      _ ≤ ∑ k ∈ P.Ω, P.π k := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => P.π_nonneg hx)
  rw [P.hπ_sum] at hsum
  have hle1 : P.piMin ≤ P.π k₁ := P.piMin_le hk₁
  have hpos2 : 0 < P.π k₂ := P.hπ_pos k₂ hk₂
  linarith

lemma log_inv_piMin_pos (hcard : 2 ≤ P.Ω.card) : 0 < Real.log (1 / P.piMin) := by
  apply Real.log_pos
  rw [one_lt_div P.piMin_pos]
  exact P.piMin_lt_one hcard

/-- Response share `p_k(G; w) = π_k w(h_G(k)) / A_w(G)`. -/
noncomputable def respShare (G : SimpleGraph V) (w : ℝ → ℝ) (k : Sym2 V) : ℝ :=
  P.π k * evalExt w (pairDist G k) / P.aggResponse G w

/-- Prior-relative KL divergence `T_w(G) = ∑_{k ∈ Ω} p_k ln(p_k / π_k)` (Eq. `eq:I`),
using Lean's `0 * log 0 = 0`. -/
noncomputable def klDistortion (G : SimpleGraph V) (w : ℝ → ℝ) : ℝ :=
  ∑ k ∈ P.Ω, P.respShare G w k * Real.log (P.respShare G w k / P.π k)

/-- Normalized response-share distortion `I_w(G) = T_w(G) / ln(1 / π_min)` (Eq. `eq:I`). -/
noncomputable def normDistortion (G : SimpleGraph V) (w : ℝ → ℝ) : ℝ :=
  P.klDistortion G w / Real.log (1 / P.piMin)

/-- Algebraic identity `T_w(G) = (∑ π_k w_k ln w_k) / A_w(G) - ln A_w(G)` whenever `A_w(G) > 0`. -/
lemma klDistortion_eq (G : SimpleGraph V) (w : ℝ → ℝ)
    (hw_nonneg : ∀ h, 0 ≤ evalExt w h) (hA : 0 < P.aggResponse G w) :
    P.klDistortion G w =
      (∑ k ∈ P.Ω, P.π k * evalExt w (pairDist G k) * Real.log (evalExt w (pairDist G k)))
        / P.aggResponse G w - Real.log (P.aggResponse G w) := by
  unfold klDistortion respShare
  set A := P.aggResponse G w
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hterm : ∀ k ∈ P.Ω,
      (P.π k * evalExt w (pairDist G k) / A) *
        Real.log ((P.π k * evalExt w (pairDist G k) / A) / P.π k)
      = (P.π k * evalExt w (pairDist G k) * Real.log (evalExt w (pairDist G k))) / A
        - (P.π k * evalExt w (pairDist G k) / A) * Real.log A := by
    intro k hk
    have hπ : P.π k ≠ 0 := ne_of_gt (P.hπ_pos k hk)
    set wk := evalExt w (pairDist G k)
    have hdiv : (P.π k * wk / A) / P.π k = wk / A := by
      field_simp [hπ, hA_ne]
    rw [hdiv]
    by_cases hwk : wk = 0
    · simp [hwk]
    · rw [Real.log_div hwk hA_ne]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    ← Finset.sum_div]
  have hAA : (∑ k ∈ P.Ω, P.π k * evalExt w (pairDist G k)) / A = 1 := by
    change A / A = 1
    exact div_self hA_ne
  rw [hAA, one_mul]

/-- Auxiliary edge-addition operation `G + {u, v}`. -/
def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Batch edge-addition operation `G + R`. -/
def addEdges (G : SimpleGraph V) (R : Set (Sym2 V)) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet R

lemma le_addEdge (G : SimpleGraph V) (u v : V) : G ≤ addEdge G u v := le_sup_left
lemma le_addEdges (G : SimpleGraph V) (R : Set (Sym2 V)) : G ≤ addEdges G R := le_sup_left

end DemandPrior

end SelfHealing
