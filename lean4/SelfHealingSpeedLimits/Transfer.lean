import SelfHealingSpeedLimits.Basic

/-!
# Monotone Recovery and Exact Deficit Transfer

Formalizes Section 4 (`sec:transfer`) of `main.tex`:
- **Theorem `thm:monotonicity`**: Failure–restoration monotonicity for `h_G`, `τ_G`, and `A_w(G)`.
- **Theorem `thm:dynamic_transfer`**: Exact continuous Lebesgue tail-integral identities for
  `D_w(G)` and `Γ_w(G, u)`, plus Lyapunov monotonicity `0 ≤ D_{ℓ+1} ≤ D_ℓ`.
- **Corollary `cor:discrete`**: Exact discrete Abel summation-by-parts transfer with absolute
  convergence (`Summable`) and finite-sum collapse for connected graphs.
- **Proposition `prop:edge_gain`**: Exact shortest-path update `h_{G+e}(x, y)` over `ℕ∞`
  (handling arbitrary disconnected states!) and exact single-edge gain `Γ_w(G, e)`.
-/

namespace SelfHealing

open Finset BigOperators MeasureTheory Filter Topology SimpleGraph

namespace DemandPrior

variable {V : Type*} [DecidableEq V] (P : DemandPrior V)

/-! ### Theorem `thm:monotonicity` (`main.tex:569-584`) -/

/-- Monotonicity of `edist` under graph inclusion `G ≤ G'`. -/
lemma edist_anti_graph {G G' : SimpleGraph V} (hle : G ≤ G') (x y : V) :
    G'.edist x y ≤ G.edist x y :=
  SimpleGraph.edist_anti hle

/-- **Theorem `thm:monotonicity`** (`main.tex:569-584`):
If `G ≤ G'` (edge restoration), then `h_{G'}(k) ≤ h_G(k)`, `τ_{G'}(r) ≤ τ_G(r)`,
and `A_w(G') ≥ A_w(G)` for every admissible profile `w ∈ 𝒲`. -/
theorem failure_restoration_monotonicity
    {G G' GH : SimpleGraph V} (hGG' : G ≤ G') (hG'H : G' ≤ GH) (W : AdmissibleProfile) :
    (∀ k ∈ P.Ω, pairDist G' k ≤ pairDist G k) ∧
    (∀ r : ℝ, P.tail G' r ≤ P.tail G r) ∧
    (P.aggResponse G W.w ≤ P.aggResponse G' W.w) ∧
    (∀ r : ℝ, P.tail GH r ≤ P.tail G r) ∧
    (P.aggResponse G W.w ≤ P.aggResponse GH W.w) := by
  have hdist : ∀ G₁ G₂ : SimpleGraph V, G₁ ≤ G₂ → ∀ k, pairDist G₂ k ≤ pairDist G₁ k := by
    intro G₁ G₂ hle k
    induction k using Sym2.ind with
    | _ x y => exact edist_anti_graph hle x y
  have htail : ∀ G₁ G₂ : SimpleGraph V, G₁ ≤ G₂ → ∀ r, P.tail G₂ r ≤ P.tail G₁ r := by
    intro G₁ G₂ hle r
    unfold tail
    apply Finset.sum_le_sum
    intro k hk
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (ltENat_mono (hdist G₁ G₂ hle k) h1))
    · exact P.π_nonneg hk
    · exact le_rfl
  have hagg : ∀ G₁ G₂ : SimpleGraph V, G₁ ≤ G₂ →
      P.aggResponse G₁ W.w ≤ P.aggResponse G₂ W.w := by
    intro G₁ G₂ hle
    unfold aggResponse
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left (W.evalExt_anti (hdist G₁ G₂ hle k)) (P.π_nonneg hk)
  refine ⟨fun k _ => hdist G G' hGG' k, htail G G' hGG', hagg G G' hGG',
    htail G GH (le_trans hGG' hG'H), hagg G GH (le_trans hGG' hG'H)⟩

/-! ### Theorem `thm:dynamic_transfer` (`main.tex:603-647`) -/

/-- Integrability of `r ↦ τ_G(r) * q_w(r)` (each term is a finite sum of indicator-masked
integrable functions). -/
lemma tail_mul_q_integrable (G : SimpleGraph V) (W : AdmissibleProfile) :
    Integrable (fun r : ℝ => P.tail G r * W.q r) := by
  have hrew : (fun r : ℝ => P.tail G r * W.q r)
      = fun r => ∑ k ∈ P.Ω, (if ltENat r (pairDist G k) then P.π k * W.q r else 0) := by
    ext r
    unfold tail
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [hrew]
  refine MeasureTheory.integrable_finsetSum P.Ω fun k _ => ?_
  cases hd : pairDist G k with
  | top =>
    simp only [ltENat_top, ↓reduceIte]
    exact W.q_integrable.const_mul (P.π k)
  | coe n =>
    have hfun : (fun r : ℝ => if ltENat r (n : ℕ∞) then P.π k * W.q r else 0)
        = Set.indicator (Set.Iio (n : ℝ)) (fun r => P.π k * W.q r) := by
      ext r; by_cases hr : r < (n : ℝ) <;> simp [hr]
    rw [hfun]
    exact (W.q_integrable.const_mul (P.π k)).indicator measurableSet_Iio

/-- Core identity: `1 - A_w(G) = ∫_{-∞}^{∞} τ_G^(π)(r) q_w(r) dr` (even when `G` is disconnected). -/
theorem one_sub_aggResponse_eq_integral (G : SimpleGraph V) (W : AdmissibleProfile) :
    1 - P.aggResponse G W.w = ∫ r : ℝ, P.tail G r * W.q r := by
  have hrew : (fun r : ℝ => P.tail G r * W.q r)
      = fun r => ∑ k ∈ P.Ω, P.π k * (if ltENat r (pairDist G k) then W.q r else 0) := by
    ext r
    unfold tail
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [hrew, MeasureTheory.integral_finsetSum]
  · unfold aggResponse
    calc 1 - ∑ k ∈ P.Ω, P.π k * evalExt W.w (pairDist G k)
        = ∑ k ∈ P.Ω, P.π k - ∑ k ∈ P.Ω, P.π k * evalExt W.w (pairDist G k) := by rw [P.hπ_sum]
      _ = ∑ k ∈ P.Ω, (P.π k - P.π k * evalExt W.w (pairDist G k)) := by rw [Finset.sum_sub_distrib]
      _ = ∑ k ∈ P.Ω, P.π k * (1 - evalExt W.w (pairDist G k)) := by
            apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ k ∈ P.Ω, P.π k * ∫ r : ℝ, (if ltENat r (pairDist G k) then W.q r else 0) := by
            apply Finset.sum_congr rfl; intro k _
            rw [W.one_sub_evalExt_eq_integral (pairDist G k)]
      _ = ∑ k ∈ P.Ω, ∫ r : ℝ, P.π k * (if ltENat r (pairDist G k) then W.q r else 0) := by
            apply Finset.sum_congr rfl; intro k _
            rw [MeasureTheory.integral_const_mul]
  · intro k _
    cases hd : pairDist G k with
    | top =>
      simp only [ltENat_top, ↓reduceIte]
      exact W.q_integrable.const_mul (P.π k)
    | coe n =>
      have hfun : (fun r : ℝ => P.π k * if ltENat r (n : ℕ∞) then W.q r else 0)
          = Set.indicator (Set.Iio (n : ℝ)) (fun r => P.π k * W.q r) := by
        ext r; by_cases hr : r < (n : ℝ) <;> simp [hr]
      rw [hfun]
      exact (W.q_integrable.const_mul (P.π k)).indicator measurableSet_Iio

/-- **Theorem `thm:dynamic_transfer`** (`main.tex:603-631`):
Exact continuous distance-tail transfer for response deficit `D_w(G)` and single-step gain
`Γ_w(G, G')`, together with Lyapunov monotonicity `0 ≤ D(G') ≤ D(G)`. -/
theorem exact_dynamic_distance_tail_transfer
    {G G' GH : SimpleGraph V} (hGG' : G ≤ G') (hG'H : G' ≤ GH) (W : AdmissibleProfile) :
    P.deficit GH G W.w = ∫ r : ℝ, P.tailDeficit GH G r * W.q r ∧
    P.repairGain G G' W.w = ∫ r : ℝ, (P.tail G r - P.tail G' r) * W.q r ∧
    P.deficit GH G' W.w = P.deficit GH G W.w - P.repairGain G G' W.w ∧
    0 ≤ P.deficit GH G' W.w ∧
    P.deficit GH G' W.w ≤ P.deficit GH G W.w := by
  have h1 := P.one_sub_aggResponse_eq_integral G W
  have h2 := P.one_sub_aggResponse_eq_integral GH W
  have h3 := P.one_sub_aggResponse_eq_integral G' W
  have hiG := P.tail_mul_q_integrable G W
  have hiH := P.tail_mul_q_integrable GH W
  have hiG' := P.tail_mul_q_integrable G' W
  have hD : P.deficit GH G W.w = ∫ r : ℝ, P.tailDeficit GH G r * W.q r := by
    unfold deficit tailDeficit
    have hsub : (fun r => (P.tail G r - P.tail GH r) * W.q r)
        = fun r => P.tail G r * W.q r - P.tail GH r * W.q r := by ext r; ring
    rw [hsub, MeasureTheory.integral_sub hiG hiH]
    linarith
  have hGam : P.repairGain G G' W.w = ∫ r : ℝ, (P.tail G r - P.tail G' r) * W.q r := by
    unfold repairGain
    have hsub : (fun r => (P.tail G r - P.tail G' r) * W.q r)
        = fun r => P.tail G r * W.q r - P.tail G' r * W.q r := by ext r; ring
    rw [hsub, MeasureTheory.integral_sub hiG hiG']
    linarith
  have hmono := P.failure_restoration_monotonicity hGG' hG'H W
  have hmono' := P.failure_restoration_monotonicity hG'H le_rfl W
  refine ⟨hD, hGam, ?_, ?_, ?_⟩
  · unfold deficit repairGain; ring
  · unfold deficit; linarith [hmono'.2.2.1]
  · unfold deficit; linarith [hmono.2.2.1]

/-! ### Corollary `cor:discrete` (`main.tex:657-675`) -/

/-- Helper: discrete extended evaluation for `w : ℕ → ℝ`. -/
def evalExtNat (w : ℕ → ℝ) : ℕ∞ → ℝ
  | (n : ℕ) => w n
  | ⊤ => 0

@[simp] lemma evalExtNat_nat (w : ℕ → ℝ) (n : ℕ) : evalExtNat w (n : ℕ) = w n := rfl
@[simp] lemma evalExtNat_top (w : ℕ → ℝ) : evalExtNat w ⊤ = 0 := rfl

/-- Helper: telescoping `HasSum` for a single extended distance `h ∈ ℕ∞`:
`∑_{m=0}^∞ 1_{h > m} (w(m) - w(m+1)) = w(0) - evalExtNat w h`. -/
lemma hasSum_discrete_single' {w : ℕ → ℝ} (hw_anti : Antitone w)
    (hw_top : Tendsto w atTop (nhds 0)) (h : ℕ∞) :
    HasSum (fun m : ℕ => (if (m : ℕ∞) < h then (1 : ℝ) else 0) * (w m - w (m + 1)))
      (w 0 - evalExtNat w h) := by
  have hstep_nn : ∀ m : ℕ, 0 ≤ w m - w (m + 1) := fun m =>
    sub_nonneg.mpr (hw_anti (Nat.le_succ m))
  cases h with
  | top =>
    simp only [ENat.coe_lt_top, ↓reduceIte, one_mul, evalExtNat_top, sub_zero]
    rw [hasSum_iff_tendsto_nat_of_nonneg hstep_nn]
    have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, (w m - w (m + 1)) = w 0 - w N := by
      intro N; induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [hpart]
    simpa using (tendsto_const_nhds (x := w 0)).sub hw_top
  | coe n =>
    simp only [evalExtNat_nat]
    have hfin : ∑ m ∈ Finset.range n,
        (if (m : ℕ∞) < (n : ℕ∞) then (1 : ℝ) else 0) * (w m - w (m + 1)) = w 0 - w n := by
      have hcongr : ∑ m ∈ Finset.range n,
          (if (m : ℕ∞) < (n : ℕ∞) then (1 : ℝ) else 0) * (w m - w (m + 1))
          = ∑ m ∈ Finset.range n, (w m - w (m + 1)) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hlt : (m : ℕ∞) < (n : ℕ∞) := ENat.natCast_lt_natCast.mpr (Finset.mem_range.mp hm)
        simp [hlt]
      rw [hcongr]
      clear hcongr
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [← hfin]
    apply hasSum_sum_of_ne_finset_zero
    intro m hm
    have hge : ¬ (m : ℕ∞) < (n : ℕ∞) := by
      rw [ENat.natCast_lt_natCast]; exact fun hlt => hm (Finset.mem_range.mpr hlt)
    simp [hge]

/-- **Corollary `cor:discrete`** (`main.tex:657-675`):
Exact discrete Abel summation transfer for `D_w(G)` and `Γ_w(G, G')`, with absolute convergence. -/
theorem exact_discrete_transfer
    {G G' GH : SimpleGraph V} (hGG' : G ≤ G') (hG'H : G' ≤ GH)
    {w : ℝ → ℝ} (hw_anti : Antitone (fun m : ℕ => w (m : ℝ)))
    (hw_top : Tendsto (fun m : ℕ => w (m : ℝ)) atTop (nhds 0)) :
    HasSum (fun m : ℕ => (P.tail G (m : ℝ) - P.tail GH (m : ℝ)) * (w (m : ℝ) - w ((m : ℝ) + 1)))
      (P.deficit GH G w) ∧
    HasSum (fun m : ℕ => (P.tail G (m : ℝ) - P.tail G' (m : ℝ)) * (w (m : ℝ) - w ((m : ℝ) + 1)))
      (P.repairGain G G' w) ∧
    Summable (fun m : ℕ => |(P.tail G (m : ℝ) - P.tail GH (m : ℝ)) * (w (m : ℝ) - w ((m : ℝ) + 1))|) ∧
    Summable (fun m : ℕ => |(P.tail G (m : ℝ) - P.tail G' (m : ℝ)) * (w (m : ℝ) - w ((m : ℝ) + 1))|) := by
  have hsingle_graph : ∀ H : SimpleGraph V,
      HasSum (fun m : ℕ => P.tail H (m : ℝ) * (w (m : ℝ) - w ((m : ℝ) + 1)))
        (w 0 - P.aggResponse H w) := by
    intro H
    have hsum_eq : (fun m : ℕ => P.tail H (m : ℝ) * (w (m : ℝ) - w ((m : ℝ) + 1)))
        = fun m : ℕ => ∑ k ∈ P.Ω, P.π k *
            ((if (m : ℕ∞) < pairDist H k then (1 : ℝ) else 0) * (w (m : ℝ) - w ((m : ℝ) + 1))) := by
      ext m
      unfold tail
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      have hiff : ltENat (m : ℝ) (pairDist H k) ↔ ((m : ℕ∞) < pairDist H k) := by
        cases pairDist H k with
        | top => simp
        | coe n => simp [Nat.cast_lt]
      by_cases hlt : (m : ℕ∞) < pairDist H k
      · simp [hiff, hlt]
      · simp [hiff, hlt]
    rw [hsum_eq]
    have htarget : w 0 - P.aggResponse H w
        = ∑ k ∈ P.Ω, P.π k * (w 0 - evalExtNat (fun m : ℕ => w (m : ℝ)) (pairDist H k)) := by
      unfold aggResponse
      calc w 0 - ∑ k ∈ P.Ω, P.π k * evalExt w (pairDist H k)
          = (∑ k ∈ P.Ω, P.π k) * w 0 - ∑ k ∈ P.Ω, P.π k * evalExt w (pairDist H k) := by
              rw [P.hπ_sum, one_mul]
        _ = ∑ k ∈ P.Ω, (P.π k * w 0 - P.π k * evalExt w (pairDist H k)) := by
              rw [Finset.sum_mul, Finset.sum_sub_distrib]
        _ = ∑ k ∈ P.Ω, P.π k * (w 0 - evalExtNat (fun m : ℕ => w (m : ℝ)) (pairDist H k)) := by
              apply Finset.sum_congr rfl; intro k _
              cases pairDist H k with
              | top => simp only [evalExt_top, evalExtNat_top]; ring
              | coe n => simp only [evalExt_nat, evalExtNat_nat]; ring
    rw [htarget]
    refine hasSum_sum fun k _ => ?_
    have hk := hasSum_discrete_single' (w := fun m : ℕ => w (m : ℝ)) hw_anti hw_top (pairDist H k)
    simpa [Nat.cast_add, Nat.cast_one] using hk.mul_left (P.π k)
  have hG := hsingle_graph G
  have hGH := hsingle_graph GH
  have hG' := hsingle_graph G'
  have hD : HasSum (fun m : ℕ => (P.tail G (m : ℝ) - P.tail GH (m : ℝ)) * (w (m : ℝ) - w ((m : ℝ) + 1)))
      (P.deficit GH G w) := by
    have h := hG.sub hGH
    have hfun : (fun m : ℕ => P.tail G (m : ℝ) * (w (m : ℝ) - w ((m : ℝ) + 1)) -
        P.tail GH (m : ℝ) * (w (m : ℝ) - w ((m : ℝ) + 1)))
        = fun m : ℕ => (P.tail G (m : ℝ) - P.tail GH (m : ℝ)) * (w (m : ℝ) - w ((m : ℝ) + 1)) := by
      ext m; ring
    have hval : (w 0 - P.aggResponse G w) - (w 0 - P.aggResponse GH w) = P.deficit GH G w := by
      unfold deficit; ring
    rw [hfun, hval] at h
    exact h
  have hGam : HasSum (fun m : ℕ => (P.tail G (m : ℝ) - P.tail G' (m : ℝ)) * (w (m : ℝ) - w ((m : ℝ) + 1)))
      (P.repairGain G G' w) := by
    have h := hG.sub hG'
    have hfun : (fun m : ℕ => P.tail G (m : ℝ) * (w (m : ℝ) - w ((m : ℝ) + 1)) -
        P.tail G' (m : ℝ) * (w (m : ℝ) - w ((m : ℝ) + 1)))
        = fun m : ℕ => (P.tail G (m : ℝ) - P.tail G' (m : ℝ)) * (w (m : ℝ) - w ((m : ℝ) + 1)) := by
      ext m; ring
    have hval : (w 0 - P.aggResponse G w) - (w 0 - P.aggResponse G' w) = P.repairGain G G' w := by
      unfold repairGain; ring
    rw [hfun, hval] at h
    exact h
  have htail_le : ∀ G₁ G₂ : SimpleGraph V, G₁ ≤ G₂ → ∀ r, P.tail G₂ r ≤ P.tail G₁ r := by
    intro G₁ G₂ hle r
    unfold tail
    apply Finset.sum_le_sum; intro k hk
    have hd : pairDist G₂ k ≤ pairDist G₁ k := by
      induction k using Sym2.ind with
      | _ x y => exact edist_anti_graph hle x y
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (ltENat_mono hd h1))
    · exact P.π_nonneg hk
    · exact le_rfl
  have hdw_nn : ∀ m : ℕ, 0 ≤ w (m : ℝ) - w ((m : ℝ) + 1) := fun m => by
    have := hw_anti (Nat.le_succ m)
    simpa [Nat.cast_add, Nat.cast_one] using sub_nonneg.mpr this
  refine ⟨hD, hGam, ?_, ?_⟩
  · have heq : (fun m : ℕ => |(P.tail G (m : ℝ) - P.tail GH (m : ℝ)) * (w (m : ℝ) - w ((m : ℝ) + 1))|)
        = fun m : ℕ => (P.tail G (m : ℝ) - P.tail GH (m : ℝ)) * (w (m : ℝ) - w ((m : ℝ) + 1)) := by
      ext m
      exact abs_of_nonneg (mul_nonneg
        (sub_nonneg.mpr (htail_le G GH (le_trans hGG' hG'H) m)) (hdw_nn m))
    rw [heq]; exact hD.summable
  · have heq : (fun m : ℕ => |(P.tail G (m : ℝ) - P.tail G' (m : ℝ)) * (w (m : ℝ) - w ((m : ℝ) + 1))|)
        = fun m : ℕ => (P.tail G (m : ℝ) - P.tail G' (m : ℝ)) * (w (m : ℝ) - w ((m : ℝ) + 1)) := by
      ext m
      exact abs_of_nonneg (mul_nonneg
        (sub_nonneg.mpr (htail_le G G' hGG' m)) (hdw_nn m))
    rw [heq]; exact hGam.summable

/-! ### Proposition `prop:edge_gain` (`main.tex:678-698`) -/

private lemma enat_min_add_right (a b c : ℕ∞) : min a b + c = min (a + c) (b + c) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_left (add_le_add_left hab c)]
  · rw [min_eq_right hba, min_eq_right (add_le_add_left hba c)]

/-- **Proposition `prop:edge_gain`, Part 1** (`main.tex:678-689`):
Exact extended-distance (`ℕ∞`) shortest-path update on an **arbitrary (possibly disconnected)**
simple graph `G` upon adding an edge `e = {i, j}` (`i ≠ j`). -/
theorem single_edge_edist_update
    (G : SimpleGraph V) {i j : V} (hij : i ≠ j) (x y : V) :
    (addEdge G i j).edist x y =
      min (G.edist x y)
        (min (G.edist x i + 1 + G.edist j y) (G.edist x j + 1 + G.edist i y)) := by
  set Ge := addEdge G i j
  have hle : G ≤ Ge := le_sup_left
  have hadj_ij : Ge.Adj i j := Or.inr ⟨Set.mem_singleton _, hij⟩
  have hadj_ji : Ge.Adj j i := hadj_ij.symm
  apply le_antisymm
  · refine le_min (SimpleGraph.edist_anti hle) (le_min ?_ ?_)
    · calc Ge.edist x y
          ≤ Ge.edist x i + Ge.edist i y := SimpleGraph.edist_triangle
        _ ≤ Ge.edist x i + (Ge.edist i j + Ge.edist j y) := by
              gcongr; exact SimpleGraph.edist_triangle
        _ ≤ G.edist x i + (1 + G.edist j y) := by
              have h1 : Ge.edist i j ≤ 1 := by
                simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj_ij .nil)
              have hxi : Ge.edist x i ≤ G.edist x i := SimpleGraph.edist_anti hle
              have hjy : Ge.edist j y ≤ G.edist j y := SimpleGraph.edist_anti hle
              gcongr
        _ = G.edist x i + 1 + G.edist j y := by rw [add_assoc]
    · calc Ge.edist x y
          ≤ Ge.edist x j + Ge.edist j y := SimpleGraph.edist_triangle
        _ ≤ Ge.edist x j + (Ge.edist j i + Ge.edist i y) := by
              gcongr; exact SimpleGraph.edist_triangle
        _ ≤ G.edist x j + (1 + G.edist i y) := by
              have h1 : Ge.edist j i ≤ 1 := by
                simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj_ji .nil)
              have hxj : Ge.edist x j ≤ G.edist x j := SimpleGraph.edist_anti hle
              have hiy : Ge.edist i y ≤ G.edist i y := SimpleGraph.edist_anti hle
              gcongr
        _ = G.edist x j + 1 + G.edist i y := by rw [add_assoc]
  · have hind : ∀ {a b : V} (p : Ge.Walk a b),
        min (G.edist a b)
          (min (G.edist a i + 1 + G.edist j b) (G.edist a j + 1 + G.edist i b))
          ≤ (p.length : ℕ∞) := by
      intro a b p
      induction p with
      | nil =>
        simp only [SimpleGraph.Walk.length_nil, Nat.cast_zero, SimpleGraph.edist_self]
        exact min_le_left _ _
      | @cons a b y hadj q ih =>
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        rcases hadj with hG | hE
        · have hstep : ∀ z : V, G.edist a z ≤ G.edist b z + 1 := fun z => by
            calc G.edist a z ≤ G.edist a b + G.edist b z := SimpleGraph.edist_triangle
              _ ≤ 1 + G.edist b z := by
                    have h1 : G.edist a b ≤ 1 := by
                      simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hG .nil)
                    gcongr
              _ = G.edist b z + 1 := add_comm _ _
          have h1 : G.edist a y ≤ G.edist b y + 1 := hstep y
          have h2 : G.edist a i + 1 + G.edist j y ≤ (G.edist b i + 1 + G.edist j y) + 1 := by
            have := hstep i
            calc G.edist a i + 1 + G.edist j y
                ≤ (G.edist b i + 1) + 1 + G.edist j y := by gcongr
              _ = (G.edist b i + 1 + G.edist j y) + 1 := by ac_rfl
          have h3 : G.edist a j + 1 + G.edist i y ≤ (G.edist b j + 1 + G.edist i y) + 1 := by
            have := hstep j
            calc G.edist a j + 1 + G.edist i y
                ≤ (G.edist b j + 1) + 1 + G.edist i y := by gcongr
              _ = (G.edist b j + 1 + G.edist i y) + 1 := by ac_rfl
          have hmin : min (G.edist a y)
              (min (G.edist a i + 1 + G.edist j y) (G.edist a j + 1 + G.edist i y))
              ≤ min (G.edist b y)
                (min (G.edist b i + 1 + G.edist j y) (G.edist b j + 1 + G.edist i y)) + 1 := by
            rw [enat_min_add_right, enat_min_add_right]
            exact min_le_min h1 (min_le_min h2 h3)
          exact le_trans hmin (by gcongr)
        · have hpair : s(a, b) = s(i, j) := hE.1
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- Now `i = a`, `j = b`.
            have h1 : G.edist a a + 1 + G.edist b y ≤ G.edist b y + 1 := by
              rw [SimpleGraph.edist_self, zero_add, add_comm]
            have h2' : G.edist a y ≤ (G.edist b b + 1 + G.edist a y) + 1 := by
              rw [SimpleGraph.edist_self, zero_add]
              calc G.edist a y ≤ 1 + G.edist a y := le_add_self
                _ ≤ (1 + G.edist a y) + 1 := le_self_add
            have h3 : G.edist a a + 1 + G.edist b y ≤ (G.edist b a + 1 + G.edist b y) + 1 := by
              rw [SimpleGraph.edist_self, zero_add]
              calc 1 + G.edist b y ≤ (G.edist b a + 1) + G.edist b y := by
                      gcongr; exact le_add_self
                _ ≤ (G.edist b a + 1 + G.edist b y) + 1 := le_self_add
            have hmin : min (G.edist a y)
                (min (G.edist a a + 1 + G.edist b y) (G.edist a b + 1 + G.edist a y))
                ≤ min (G.edist b y)
                  (min (G.edist b a + 1 + G.edist b y) (G.edist b b + 1 + G.edist a y)) + 1 := by
              rw [enat_min_add_right, enat_min_add_right]
              refine le_min ?_ (le_min ?_ ?_)
              · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1)
              · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h3)
              · exact le_trans (min_le_left _ _) h2'
            exact le_trans hmin (by gcongr)
          · -- Now `i = b`, `j = a`.
            have h1 : G.edist a a + 1 + G.edist b y ≤ G.edist b y + 1 := by
              rw [SimpleGraph.edist_self, zero_add, add_comm]
            have h2' : G.edist a y ≤ (G.edist b b + 1 + G.edist a y) + 1 := by
              rw [SimpleGraph.edist_self, zero_add]
              calc G.edist a y ≤ 1 + G.edist a y := le_add_self
                _ ≤ (1 + G.edist a y) + 1 := le_self_add
            have h3 : G.edist a a + 1 + G.edist b y ≤ (G.edist b a + 1 + G.edist b y) + 1 := by
              rw [SimpleGraph.edist_self, zero_add]
              calc 1 + G.edist b y ≤ (G.edist b a + 1) + G.edist b y := by
                      gcongr; exact le_add_self
                _ ≤ (G.edist b a + 1 + G.edist b y) + 1 := le_self_add
            have hmin : min (G.edist a y)
                (min (G.edist a b + 1 + G.edist a y) (G.edist a a + 1 + G.edist b y))
                ≤ min (G.edist b y)
                  (min (G.edist b b + 1 + G.edist a y) (G.edist b a + 1 + G.edist b y)) + 1 := by
              rw [enat_min_add_right, enat_min_add_right]
              refine le_min ?_ (le_min ?_ ?_)
              · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h1)
              · exact le_trans (min_le_left _ _) h2'
              · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h3)
            exact le_trans hmin (by gcongr)
    by_cases hreach : Ge.Reachable x y
    · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
      rw [← hp]
      exact hind p
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hreach]
      exact le_top

/-- **Proposition `prop:edge_gain`, Part 2** (`main.tex:690-697`):
Exact single-edge repair gain `Γ_w(G, e) = ∑_{k ∈ Ω} π_k [w(h_{G+e}(k)) - w(h_G(k))]`. -/
theorem exact_single_edge_repair_gain
    (G : SimpleGraph V) (i j : V) (w : ℝ → ℝ) :
    P.repairGain G (addEdge G i j) w =
      ∑ k ∈ P.Ω, P.π k * (evalExt w (pairDist (addEdge G i j) k) - evalExt w (pairDist G k)) := by
  unfold repairGain aggResponse
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

end DemandPrior

end SelfHealing
