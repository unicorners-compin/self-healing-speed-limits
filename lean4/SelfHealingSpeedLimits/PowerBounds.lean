import SelfHealingSpeedLimits.TimeAndUniversal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Topology-Induced Bounds on Repair Power

Formalizes Section 5 (`sec:topological_power`) of `main.tex`:
- **Proposition `prop:gain_dichotomy`**: Single-edge reconnection–shortcut mutual exclusivity.
- **Theorem `thm:influence_bound`**: Pair-influence mass and local detour-stretch upper bounds
  on repair gain and shortcut repair power.
- **Proposition `prop:batch_influence`**: Batch-action influence upper bound (superadditivity
  5-node counterexample is proved symbolically in `DistortionAndCert.lean`).
- **Corollary `cor:topological_speed_limit`**: Topology-derived speed limit.
- **Theorem `thm:two_phase_cumulative`**: Two-phase per-edge cumulative speed limit and the
  four-term chain `N_LB^{top} ≤ N_LB^{2p,top} ≤ N_LB^{2p,ex} ≤ N_w^*`.
- **Corollary `cor:heterogeneous_knapsack`**: Fractional-knapsack time lower bound for
  heterogeneous edge costs, greedy optimality, and strict dominance over single-step ceiling.
- **Proposition `prop:poly_sandwich`**: Polynomial-time sandwich per-edge ceilings and sound
  relaxations `N_LB^{2p,poly} ≤ N_LB^{2p,ex}` and `T_LB^{cum,poly} ≤ T_LB^{cum,ex}`.
-/

namespace SelfHealing

open Finset BigOperators SimpleGraph

namespace DemandPrior

variable {V : Type*} [DecidableEq V] (P : DemandPrior V)

/-! ### Affected pair sets, masses, and gain decomposition (`eq:newly_connected_pairs`..`eq:shortcut_gain`) -/

/-- Newly connected pairs `𝒞(G, G') = {k ∈ Ω : h_G(k) = ∞, h_{G'}(k) < ∞}`. -/
noncomputable def newlyConnected (G G' : SimpleGraph V) : Finset (Sym2 V) :=
  P.Ω.filter fun k => pairDist G k = ⊤ ∧ pairDist G' k < ⊤

/-- Finitely improved pairs `ℱ(G, G') = {k ∈ Ω : h_{G'}(k) < h_G(k) < ∞}`. -/
noncomputable def finiteImproved (G G' : SimpleGraph V) : Finset (Sym2 V) :=
  P.Ω.filter fun k => pairDist G' k < pairDist G k ∧ pairDist G k < ⊤

/-- Reconnection affected demand mass `M^∞(G, G')`. -/
noncomputable def massInf (G G' : SimpleGraph V) : ℝ :=
  ∑ k ∈ P.newlyConnected G G', P.π k

/-- Shortcut affected demand mass `M^f(G, G')`. -/
noncomputable def massFin (G G' : SimpleGraph V) : ℝ :=
  ∑ k ∈ P.finiteImproved G G', P.π k

/-- Weighted finite-distance reduction `R(G, G') = ∑_{k ∈ ℱ} π_k (h_G(k) - h_{G'}(k))`. -/
noncomputable def weightedReduction (G G' : SimpleGraph V) : ℝ :=
  ∑ k ∈ P.finiteImproved G G', P.π k * (((pairDist G k).toNat : ℝ) - ((pairDist G' k).toNat : ℝ))

/-- Reconnection gain `Γ_w^{rec}(G, G')`. -/
noncomputable def recGain (G G' : SimpleGraph V) (w : ℝ → ℝ) : ℝ :=
  ∑ k ∈ P.newlyConnected G G', P.π k * evalExt w (pairDist G' k)

/-- Shortcut gain `Γ_w^{sh}(G, G')`. -/
noncomputable def shGain (G G' : SimpleGraph V) (w : ℝ → ℝ) : ℝ :=
  ∑ k ∈ P.finiteImproved G G',
    P.π k * (evalExt w (pairDist G' k) - evalExt w (pairDist G k))

lemma disjoint_newlyConnected_finiteImproved (G G' : SimpleGraph V) :
    Disjoint (P.newlyConnected G G') (P.finiteImproved G G') := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  have h1 := (Finset.mem_filter.mp hk1).2.1
  have h2 := (Finset.mem_filter.mp hk2).2.2
  rw [h1] at h2
  exact lt_irrefl ⊤ h2

/-- Exact algebraic gain decomposition `Γ_w(G, G') = Γ_w^{rec}(G, G') + Γ_w^{sh}(G, G')`
(`eq:gain_decomposition`) for any `G ≤ G'`. -/
theorem gain_decomposition {G G' : SimpleGraph V} (hle : G ≤ G') (w : ℝ → ℝ) :
    P.repairGain G G' w = P.recGain G G' w + P.shGain G G' w := by
  have hdiff : P.repairGain G G' w =
      ∑ k ∈ P.Ω, P.π k * (evalExt w (pairDist G' k) - evalExt w (pairDist G k)) := by
    unfold repairGain aggResponse
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hdiff]
  have hdisj := P.disjoint_newlyConnected_finiteImproved G G'
  have hsub : P.newlyConnected G G' ∪ P.finiteImproved G G' ⊆ P.Ω := by
    intro k hk
    rcases Finset.mem_union.mp hk with h | h <;> exact (Finset.mem_filter.mp h).1
  have hzero : ∀ k ∈ P.Ω, k ∉ P.newlyConnected G G' ∪ P.finiteImproved G G' →
      P.π k * (evalExt w (pairDist G' k) - evalExt w (pairDist G k)) = 0 := by
    intro k hk hnot
    have hd_le : pairDist G' k ≤ pairDist G k := by
      induction k using Sym2.ind with
      | _ x y => exact edist_anti_graph hle x y
    rcases eq_or_lt_of_le hd_le with heq | hlt
    · simp [heq]
    · exfalso
      cases hG : pairDist G k with
      | top =>
        rw [hG] at hlt
        exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hG, hlt⟩))
      | coe n =>
        rw [hG] at hlt
        exact hnot (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hk, by rw [hG]; exact hlt, by rw [hG]; exact ENat.natCast_lt_top n⟩))
  rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
  congr 1
  unfold recGain
  refine Finset.sum_congr rfl fun k hk => ?_
  have htop := (Finset.mem_filter.mp hk).2.1
  rw [htop, evalExt_top, sub_zero]

/-! ### Proposition `prop:gain_dichotomy` (`main.tex:757-766`) -/

/-- **Proposition `prop:gain_dichotomy`** (`main.tex:757-766`):
Adding a single edge `e = {u, v}` (`u ≠ v`) is either a pure reconnection action (`h_G(u, v) = ∞`,
so `ℱ_e(G) = ∅` and `Γ_w = Γ_w^{rec}`) or a pure shortcut action (`h_G(u, v) < ∞`, so
`𝒞_e(G) = ∅` and `Γ_w = Γ_w^{sh}`), never both. -/
theorem single_edge_gain_dichotomy
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (w : ℝ → ℝ) :
    (G.edist u v = ⊤ →
      P.finiteImproved G (addEdge G u v) = ∅ ∧
      P.repairGain G (addEdge G u v) w = P.recGain G (addEdge G u v) w) ∧
    (G.edist u v < ⊤ →
      P.newlyConnected G (addEdge G u v) = ∅ ∧
      P.repairGain G (addEdge G u v) w = P.shGain G (addEdge G u v) w) := by
  set Ge := addEdge G u v
  constructor
  · intro hinf
    have hnot_uv : ¬ G.Reachable u v := by
      intro hr
      exact (SimpleGraph.edist_ne_top_iff_reachable.mpr hr) hinf
    have hF_empty : P.finiteImproved G Ge = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨hlt, hfin⟩
      induction k using Sym2.ind with
      | _ x y =>
        simp only [pairDist_mk] at hlt hfin
        rw [single_edge_edist_update G huv x y] at hlt
        have hlt_min : min (G.edist x u + 1 + G.edist v y) (G.edist x v + 1 + G.edist u y)
            < G.edist x y := by
          by_contra hge
          push Not at hge
          rw [min_eq_left hge] at hlt
          exact lt_irrefl _ hlt
        have hxy : G.Reachable x y := SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt hfin)
        rcases lt_or_ge (G.edist x u + 1 + G.edist v y) (G.edist x v + 1 + G.edist u y) with h1 | h2
        · rw [min_eq_left (le_of_lt h1)] at hlt_min
          have hlt_top : G.edist x u + 1 + G.edist v y < ⊤ := lt_trans hlt_min hfin
          have hxu : G.Reachable x u := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by
            simp [ht] at hlt_top
          have hvy : G.Reachable v y := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by
            simp [ht] at hlt_top
          exact hnot_uv (hxu.symm.trans (hxy.trans hvy.symm))
        · rw [min_eq_right h2] at hlt_min
          have hlt_top : G.edist x v + 1 + G.edist u y < ⊤ := lt_trans hlt_min hfin
          have hxv : G.Reachable x v := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by
            simp [ht] at hlt_top
          have huy : G.Reachable u y := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by
            simp [ht] at hlt_top
          exact hnot_uv (huy.trans (hxy.symm.trans hxv))
    refine ⟨hF_empty, ?_⟩
    rw [P.gain_decomposition (le_addEdge G u v) w]
    unfold shGain; rw [hF_empty, Finset.sum_empty, add_zero]
  · intro hfin_uv
    have huv_r : G.Reachable u v :=
      SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt hfin_uv)
    have hC_empty : P.newlyConnected G Ge = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨htop, hlt_top⟩
      induction k using Sym2.ind with
      | _ x y =>
        simp only [pairDist_mk] at htop hlt_top
        have hnot_xy : ¬ G.Reachable x y := fun hr =>
          (SimpleGraph.edist_ne_top_iff_reachable.mpr hr) htop
        rw [single_edge_edist_update G huv x y, htop, min_eq_right le_top] at hlt_top
        rcases min_lt_iff.mp hlt_top with h1 | h2
        · have hxu : G.Reachable x u := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by
            simp [ht] at h1
          have hvy : G.Reachable v y := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by
            simp [ht] at h1
          exact hnot_xy (hxu.trans (huv_r.trans hvy))
        · have hxv : G.Reachable x v := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by
            simp [ht] at h2
          have huy : G.Reachable u y := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by
            simp [ht] at h2
          exact hnot_xy (hxv.trans (huv_r.symm.trans huy))
    refine ⟨hC_empty, ?_⟩
    rw [P.gain_decomposition (le_addEdge G u v) w]
    unfold recGain; rw [hC_empty, Finset.sum_empty, zero_add]

/-! ### Theorem `thm:influence_bound` & Proposition `prop:batch_influence` (`main.tex:770-862`) -/

/-- General influence-mass bound for ANY transition `G ≤ G'` (covers both
**Theorem `thm:influence_bound` Eq. `eq:influence_bound`** and
**Proposition `prop:batch_influence` Eq. `eq:batch_influence_bound`**). -/
theorem general_influence_mass_bound
    {G G' : SimpleGraph V} (hle : G ≤ G') {w : ℝ → ℝ}
    (hw_anti : Antitone (fun m : ℕ => w (m : ℝ)))
    (hw_nonneg : ∀ m : ℕ, 0 ≤ w (m : ℝ)) (hw_le1 : ∀ m : ℕ, w (m : ℝ) ≤ 1) :
    P.repairGain G G' w ≤
      P.massInf G G' + min (P.massFin G G') (discreteLip (fun m : ℕ => w (m : ℝ)) * P.weightedReduction G G') := by
  rw [P.gain_decomposition hle w]
  have hrec : P.recGain G G' w ≤ P.massInf G G' := by
    unfold recGain massInf
    refine Finset.sum_le_sum fun k hk => ?_
    have hkΩ : k ∈ P.Ω := (Finset.mem_filter.mp hk).1
    have hle1 : evalExt w (pairDist G' k) ≤ 1 := by
      cases pairDist G' k with
      | top => norm_num
      | coe n => exact hw_le1 n
    calc P.π k * evalExt w (pairDist G' k) ≤ P.π k * 1 :=
            mul_le_mul_of_nonneg_left hle1 (P.π_nonneg hkΩ)
      _ = P.π k := mul_one _
  have hsh_mass : P.shGain G G' w ≤ P.massFin G G' := by
    unfold shGain massFin
    refine Finset.sum_le_sum fun k hk => ?_
    have hkΩ : k ∈ P.Ω := (Finset.mem_filter.mp hk).1
    have hfin := (Finset.mem_filter.mp hk).2.2
    have hlt := (Finset.mem_filter.mp hk).2.1
    have hfin' : pairDist G' k < ⊤ := lt_trans hlt hfin
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
    obtain ⟨n', hn'⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin')
    rw [← hn, ← hn', evalExt_nat, evalExt_nat]
    have hdiff_le : w (n' : ℝ) - w (n : ℝ) ≤ 1 := by linarith [hw_le1 n', hw_nonneg n]
    calc P.π k * (w (n' : ℝ) - w (n : ℝ)) ≤ P.π k * 1 :=
            mul_le_mul_of_nonneg_left hdiff_le (P.π_nonneg hkΩ)
      _ = P.π k := mul_one _
  have hsh_lip : P.shGain G G' w ≤
      discreteLip (fun m : ℕ => w (m : ℝ)) * P.weightedReduction G G' := by
    unfold shGain weightedReduction
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkΩ : k ∈ P.Ω := (Finset.mem_filter.mp hk).1
    have hfin := (Finset.mem_filter.mp hk).2.2
    have hlt := (Finset.mem_filter.mp hk).2.1
    have hfin' : pairDist G' k < ⊤ := lt_trans hlt hfin
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
    obtain ⟨n', hn'⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin')
    rw [← hn, ← hn', evalExt_nat, evalExt_nat, ENat.toNat_coe, ENat.toNat_coe]
    have hle_n : n' ≤ n := ENat.natCast_le_natCast.mp (by rw [hn', hn]; exact le_of_lt hlt)
    have hlip := sub_le_discreteLip_mul hw_nonneg hw_le1 hle_n
    have hsub_cast : ((n - n' : ℕ) : ℝ) = (n : ℝ) - (n' : ℝ) := Nat.cast_sub hle_n
    rw [hsub_cast] at hlip
    calc P.π k * (w (n' : ℝ) - w (n : ℝ))
        ≤ P.π k * (discreteLip (fun m : ℕ => w (m : ℝ)) * ((n : ℝ) - (n' : ℝ))) :=
            mul_le_mul_of_nonneg_left hlip (P.π_nonneg hkΩ)
      _ = discreteLip (fun m : ℕ => w (m : ℝ)) * (P.π k * ((n : ℝ) - (n' : ℝ))) := by ring
  linarith [le_min hsh_mass hsh_lip]

/-- **Theorem `thm:influence_bound`, Detour-Stretch Bounds** (`main.tex:782-808`):
For a shortcut edge `e = {u, v}` (`u ≠ v`, `h_G(u, v) < ∞`) with detour stretch
`s_G(e) = h_G(u, v) - 1`, every pair `k ∈ ℱ_e(G)` satisfies `h_G(k) - h_{G+e}(k) ≤ s_G(e)`,
hence `R_e(G) ≤ s_G(e) M_e^f(G)`, `Γ_w(G, e) ≤ M_e^f(G) min(1, L_w s_G(e))`, and
`V_w(G, e) ≤ M_e^f(G) min(1, L_w s_G(e)) / c` for `c > 0`. -/
theorem shortcut_detour_stretch_bounds
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hfin_uv : G.edist u v < ⊤)
    {w : ℝ → ℝ} (hw_anti : Antitone (fun m : ℕ => w (m : ℝ)))
    (hw_nonneg : ∀ m : ℕ, 0 ≤ w (m : ℝ)) (hw_le1 : ∀ m : ℕ, w (m : ℝ) ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    let Ge := addEdge G u v
    let sG : ℝ := ((G.edist u v).toNat : ℝ) - 1
    let Lw := discreteLip (fun m : ℕ => w (m : ℝ))
    (∀ k ∈ P.finiteImproved G Ge,
      ((pairDist G k).toNat : ℝ) - ((pairDist Ge k).toNat : ℝ) ≤ sG) ∧
    P.weightedReduction G Ge ≤ sG * P.massFin G Ge ∧
    P.repairGain G Ge w ≤ P.massFin G Ge * min 1 (Lw * sG) ∧
    P.repairPower G Ge w c ≤ P.massFin G Ge * min 1 (Lw * sG) / c := by
  intro Ge sG Lw
  obtain ⟨duv, hduv⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin_uv)
  have hduv_pos : 1 ≤ duv := by
    by_contra hlt
    have h0 : duv = 0 := by omega
    rw [h0, Nat.cast_zero] at hduv
    exact huv (SimpleGraph.edist_eq_zero_iff.mp hduv.symm)
  have hpair : ∀ k ∈ P.finiteImproved G Ge,
      ((pairDist G k).toNat : ℝ) - ((pairDist Ge k).toNat : ℝ) ≤ sG := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨hlt, hfin⟩
    induction k using Sym2.ind with
    | _ x y =>
      simp only [pairDist_mk] at hlt hfin ⊢
      have hfin' : Ge.edist x y < ⊤ := lt_trans hlt hfin
      obtain ⟨dxy, hdxy⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
      obtain ⟨dxy', hdxy'⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin')
      have hupd := single_edge_edist_update G huv x y
      have hmin_eq : Ge.edist x y =
          min (G.edist x u + 1 + G.edist v y) (G.edist x v + 1 + G.edist u y) := by
        rw [hupd] at hlt ⊢
        by_contra hne
        have hle1 : G.edist x y ≤ min (G.edist x u + 1 + G.edist v y) (G.edist x v + 1 + G.edist u y) := by
          rcases le_total (G.edist x y)
              (min (G.edist x u + 1 + G.edist v y) (G.edist x v + 1 + G.edist u y)) with h | h
          · exact h
          · exact False.elim (hne (min_eq_right h))
        rw [min_eq_left hle1] at hlt
        exact lt_irrefl _ hlt
      -- In either orientation, triangle inequality gives `dxy ≤ dxy' + duv - 1`.
      have hle_enat : G.edist x y + 1 ≤ Ge.edist x y + G.edist u v := by
        rw [hmin_eq]
        rcases le_total (G.edist x u + 1 + G.edist v y) (G.edist x v + 1 + G.edist u y) with h1 | h2
        · rw [min_eq_left h1]
          calc G.edist x y + 1
              ≤ (G.edist x u + G.edist u y) + 1 := by gcongr; exact SimpleGraph.edist_triangle
            _ ≤ (G.edist x u + (G.edist u v + G.edist v y)) + 1 := by
                  gcongr; exact SimpleGraph.edist_triangle
            _ = (G.edist x u + 1 + G.edist v y) + G.edist u v := by ac_rfl
        · rw [min_eq_right h2]
          calc G.edist x y + 1
              ≤ (G.edist x v + G.edist v y) + 1 := by gcongr; exact SimpleGraph.edist_triangle
            _ ≤ (G.edist x v + (G.edist v u + G.edist u y)) + 1 := by
                  gcongr; exact SimpleGraph.edist_triangle
            _ = (G.edist x v + 1 + G.edist u y) + G.edist u v := by
                  rw [SimpleGraph.edist_comm (u := v) (v := u)]; ac_rfl
      simp only [sG]
      rw [← hdxy, ← hdxy', ← hduv] at hle_enat ⊢
      simp only [ENat.toNat_natCast]
      have hnat : dxy + 1 ≤ dxy' + duv := by
        have hcast : ((dxy + 1 : ℕ) : ℕ∞) ≤ ((dxy' + duv : ℕ) : ℕ∞) := by
          simpa [Nat.cast_add, Nat.cast_one] using hle_enat
        exact ENat.natCast_le_natCast.mp hcast
      have hreal : (dxy : ℝ) + 1 ≤ (dxy' : ℝ) + (duv : ℝ) := by exact_mod_cast hnat
      linarith
  have hR : P.weightedReduction G Ge ≤ sG * P.massFin G Ge := by
    unfold weightedReduction massFin
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkΩ : k ∈ P.Ω := (Finset.mem_filter.mp hk).1
    have hpk := hpair k hk
    have hmul := mul_le_mul_of_nonneg_left hpk (P.π_nonneg hkΩ)
    linarith
  have hC_empty : P.newlyConnected G Ge = ∅ := (P.single_edge_gain_dichotomy G huv w).2 hfin_uv |>.1
  have hMinf0 : P.massInf G Ge = 0 := by unfold massInf; rw [hC_empty, Finset.sum_empty]
  have hMfin_nn : 0 ≤ P.massFin G Ge :=
    Finset.sum_nonneg fun k hk => P.π_nonneg (Finset.mem_filter.mp hk).1
  have hLw_nn : 0 ≤ Lw := discreteLip_nonneg hw_anti hw_nonneg hw_le1
  have hG_bound : P.repairGain G Ge w ≤ P.massFin G Ge * min 1 (Lw * sG) := by
    have hgen := P.general_influence_mass_bound (le_addEdge G u v) hw_anti hw_nonneg hw_le1
    rw [hMinf0, zero_add] at hgen
    have h1 : min (P.massFin G Ge) (Lw * P.weightedReduction G Ge)
        ≤ min (P.massFin G Ge) (Lw * (sG * P.massFin G Ge)) :=
      min_le_min le_rfl (mul_le_mul_of_nonneg_left hR hLw_nn)
    have h2 : min (P.massFin G Ge) (Lw * (sG * P.massFin G Ge))
        = P.massFin G Ge * min 1 (Lw * sG) := by
      have hrw : Lw * (sG * P.massFin G Ge) = P.massFin G Ge * (Lw * sG) := by ring
      rw [hrw]
      calc min (P.massFin G Ge) (P.massFin G Ge * (Lw * sG))
          = min (P.massFin G Ge * 1) (P.massFin G Ge * (Lw * sG)) := by rw [mul_one]
        _ = P.massFin G Ge * min 1 (Lw * sG) := (mul_min_of_nonneg _ _ hMfin_nn).symm
    linarith
  refine ⟨hpair, hR, hG_bound, ?_⟩
  unfold repairPower
  exact div_le_div_of_nonneg_right hG_bound (le_of_lt hc)

/-! ### Corollary `cor:topological_speed_limit` (`main.tex:883-895`) -/

/-- **Corollary `cor:topological_speed_limit`** (`main.tex:883-895`):
For single-edge repairs whose per-step topological power ceiling is bounded by `V̄_top > 0`,
any schedule reaching `A_tar` obeys `∑ c_ℓ ≥ (D_0 - D_tar) / V̄_top`. If `V̄_top = 0`, no
schedule reaches `A_tar > A_w(G_0)`. -/
theorem topological_speed_limit
    {GH : SimpleGraph V} {w : ℝ → ℝ} {N : ℕ}
    (G : ℕ → SimpleGraph V) (c : ℕ → ℝ) {A_tar Vbar_top : ℝ}
    (hw_anti : Antitone (fun m : ℕ => w (m : ℝ)))
    (hw_nonneg : ∀ m : ℕ, 0 ≤ w (m : ℝ)) (hw_le1 : ∀ m : ℕ, w (m : ℝ) ≤ 1)
    (hmono : ∀ ℓ < N, G ℓ ≤ G (ℓ + 1))
    (hc_pos : ∀ ℓ < N, 0 < c ℓ)
    (htop : ∀ ℓ < N,
      (P.massInf (G ℓ) (G (ℓ + 1)) +
        min (P.massFin (G ℓ) (G (ℓ + 1)))
          (discreteLip (fun m : ℕ => w (m : ℝ)) * P.weightedReduction (G ℓ) (G (ℓ + 1)))) / c ℓ
      ≤ Vbar_top) :
    (0 < Vbar_top → A_tar ≤ P.aggResponse (G N) w →
      (P.deficit GH (G 0) w - (P.aggResponse GH w - A_tar)) / Vbar_top
        ≤ ∑ ℓ ∈ Finset.range N, c ℓ) ∧
    (Vbar_top = 0 → P.aggResponse (G 0) w < A_tar → ¬ (A_tar ≤ P.aggResponse (G N) w)) := by
  have hpow : ∀ ℓ < N, P.repairPower (G ℓ) (G (ℓ + 1)) w (c ℓ) ≤ Vbar_top := by
    intro ℓ hℓ
    unfold repairPower
    have hinf := P.general_influence_mass_bound (hmono ℓ hℓ) hw_anti hw_nonneg hw_le1
    exact le_trans (div_le_div_of_nonneg_right hinf (le_of_lt (hc_pos ℓ hℓ))) (htop ℓ hℓ)
  constructor
  · intro hVpos hreach
    have h := P.algorithm_independent_speed_limit (GH := GH) G c hVpos hc_pos hpow hreach
    linarith [h.1, h.2]
  · intro hV0 hlt
    have hzero : ∀ ℓ < N, P.repairPower (G ℓ) (G (ℓ + 1)) w (c ℓ) = 0 := by
      intro ℓ hℓ
      have hle0 : P.repairPower (G ℓ) (G (ℓ + 1)) w (c ℓ) ≤ 0 := by
        simpa [hV0] using hpow ℓ hℓ
      have hge0 : 0 ≤ P.repairPower (G ℓ) (G (ℓ + 1)) w (c ℓ) := by
        unfold repairPower repairGain aggResponse
        apply div_nonneg _ (le_of_lt (hc_pos ℓ hℓ))
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun k hk => ?_
        have hd : pairDist (G (ℓ + 1)) k ≤ pairDist (G ℓ) k := by
          induction k using Sym2.ind with
          | _ x y => exact edist_anti_graph (hmono ℓ hℓ) x y
        have hw_le : evalExt w (pairDist (G ℓ) k) ≤ evalExt w (pairDist (G (ℓ + 1)) k) := by
          cases h1 : pairDist (G ℓ) k with
          | top =>
            simp only [evalExt_top]
            cases pairDist (G (ℓ + 1)) k with
            | top => exact le_rfl
            | coe n => exact hw_nonneg n
          | coe m =>
            rw [h1] at hd
            cases h2 : pairDist (G (ℓ + 1)) k with
            | top =>
              rw [h2] at hd
              exact (ENat.natCast_ne_top m (top_unique hd)).elim
            | coe n =>
              rw [h2] at hd
              exact hw_anti (ENat.natCast_le_natCast.mp hd)
        have hmul := mul_le_mul_of_nonneg_left hw_le (P.π_nonneg hk)
        linarith
      exact le_antisymm hle0 hge0
    exact P.algorithm_independent_speed_limit_zero G c hlt hc_pos hzero

/-! ### Theorem `thm:two_phase_cumulative` (`main.tex:907-974`) -/

/-- Adding an edge `{u, v}` between two vertices in DIFFERENT connected components strictly
decreases the number of connected components (hence decreases it by at least 1). -/
lemma card_connectedComponent_addEdge_lt
    [Fintype V] (G : SimpleGraph V) {u v : V} (huv : ¬ G.Reachable u v)
    [Fintype G.ConnectedComponent] [Fintype (addEdge G u v).ConnectedComponent] :
    Fintype.card (addEdge G u v).ConnectedComponent < Fintype.card G.ConnectedComponent := by
  set Ge := addEdge G u v
  have hle : G ≤ Ge := le_addEdge G u v
  let f : G.ConnectedComponent → Ge.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hsurj : Function.Surjective f := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x => exact ⟨G.connectedComponentMk x, rfl⟩
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hne_uv : u ≠ v := fun h => huv (h ▸ SimpleGraph.Reachable.refl u)
    have hadj : Ge.Adj u v := Or.inr ⟨Set.mem_singleton _, hne_uv⟩
    have heq_f : f (G.connectedComponentMk u) = f (G.connectedComponentMk v) := by
      change Ge.connectedComponentMk u = Ge.connectedComponentMk v
      exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    have heq_c : G.connectedComponentMk u = G.connectedComponentMk v := hinj heq_f
    exact huv (SimpleGraph.ConnectedComponent.exact heq_c)
  -- `Fintype.card_lt_of_surjective_not_injective` via `Function.Surjective.exists_rightInverse`
  -- or directly: `f` restricted to `Finset.univ.erase (G.connectedComponentMk v)` is still surjective!
  have hne_c : G.connectedComponentMk u ≠ G.connectedComponentMk v := fun h =>
    huv (SimpleGraph.ConnectedComponent.exact h)
  have hne_uv : u ≠ v := fun h => huv (h ▸ SimpleGraph.Reachable.refl u)
  have hadj : Ge.Adj u v := Or.inr ⟨Set.mem_singleton _, hne_uv⟩
  have heq_f : f (G.connectedComponentMk u) = f (G.connectedComponentMk v) := by
    change Ge.connectedComponentMk u = Ge.connectedComponentMk v
    exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  classical
  have hsub_surj : (Finset.univ.erase (G.connectedComponentMk v)).image f = Finset.univ := by
    ext c
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
    obtain ⟨a, rfl⟩ := hsurj c
    by_cases ha : a = G.connectedComponentMk v
    · exact ⟨G.connectedComponentMk u, hne_c, by rw [ha, heq_f]⟩
    · exact ⟨a, ha, rfl⟩
  have hcard_le : Fintype.card Ge.ConnectedComponent
      ≤ (Finset.univ.erase (G.connectedComponentMk v)).card := by
    calc Fintype.card Ge.ConnectedComponent
        = (Finset.univ : Finset Ge.ConnectedComponent).card := rfl
      _ = ((Finset.univ.erase (G.connectedComponentMk v)).image f).card := by rw [hsub_surj]
      _ ≤ (Finset.univ.erase (G.connectedComponentMk v)).card := Finset.card_image_le
  have herase : (Finset.univ.erase (G.connectedComponentMk v)).card + 1
      = Fintype.card G.ConnectedComponent := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card G.ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk v⟩
    omega
  have hlt : Fintype.card Ge.ConnectedComponent < Fintype.card G.ConnectedComponent := by omega
  convert hlt using 1
  congr 1
  exact Subsingleton.elim _ _

/-- Adding an edge `{u, v}` between two vertices in the SAME connected component preserves the
number of connected components. -/
lemma card_connectedComponent_addEdge_le
    [Fintype V] (G : SimpleGraph V) (u v : V)
    [Fintype G.ConnectedComponent] [Fintype (addEdge G u v).ConnectedComponent] :
    Fintype.card (addEdge G u v).ConnectedComponent ≤ Fintype.card G.ConnectedComponent := by
  let f : G.ConnectedComponent → (addEdge G u v).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (le_addEdge G u v))
  have hsurj : Function.Surjective f := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x => exact ⟨G.connectedComponentMk x, rfl⟩
  exact Fintype.card_le_of_surjective f hsurj

/-- Total initial reconnection response budget `Δ_w^{rec}(G_0)` (`eq:rec_budget`). -/
noncomputable def recBudget (GH G0 : SimpleGraph V) (w : ℝ → ℝ) : ℝ :=
  ∑ k ∈ P.Ω.filter (fun k => pairDist G0 k = ⊤), P.π k * evalExt w (pairDist GH k)

/-- Topological reconnection budget `Δ_top^{rec}(G_0)` (`eq:rec_budget`). -/
noncomputable def recBudgetTop (G0 : SimpleGraph V) : ℝ :=
  ∑ k ∈ P.Ω.filter (fun k => pairDist G0 k = ⊤), P.π k

lemma recBudget_le_top (GH G0 : SimpleGraph V) {w : ℝ → ℝ} (hw_le1 : ∀ m : ℕ, w (m : ℝ) ≤ 1) :
    P.recBudget GH G0 w ≤ P.recBudgetTop G0 := by
  unfold recBudget recBudgetTop
  refine Finset.sum_le_sum fun k hk => ?_
  have hkΩ := (Finset.mem_filter.mp hk).1
  have hle1 : evalExt w (pairDist GH k) ≤ 1 := by
    cases pairDist GH k with
    | top => norm_num
    | coe n => exact hw_le1 n
  calc P.π k * evalExt w (pairDist GH k) ≤ P.π k * 1 :=
          mul_le_mul_of_nonneg_left hle1 (P.π_nonneg hkΩ)
    _ = P.π k := mul_one _

/-- Exact maximum sum of `f` over `r`-element subsets of `F` (equals the sum of the top-`r`
sorted values of `f` on `F`, for `r ≤ F.card`). -/
noncomputable def topKSum {α : Type*} [DecidableEq α] (F : Finset α) (f : α → ℝ) (r : ℕ) : ℝ :=
  if h : (F.powersetCard r).Nonempty then
    (F.powersetCard r).sup' h (fun S => ∑ e ∈ S, f e)
  else 0

lemma sum_subset_le_topKSum {α : Type*} [DecidableEq α] {F S : Finset α}
    (hSF : S ⊆ F) (f : α → ℝ) :
    ∑ e ∈ S, f e ≤ topKSum F f S.card := by
  have hmem : S ∈ F.powersetCard S.card := Finset.mem_powersetCard.mpr ⟨hSF, rfl⟩
  have hne : (F.powersetCard S.card).Nonempty := ⟨S, hmem⟩
  unfold topKSum
  rw [dif_pos hne]
  exact Finset.le_sup' (fun T => ∑ e ∈ T, f e) hmem

lemma topKSum_mono {α : Type*} [DecidableEq α] {F : Finset α} {f g : α → ℝ}
    (hfg : ∀ e ∈ F, f e ≤ g e) (r : ℕ) :
    topKSum F f r ≤ topKSum F g r := by
  unfold topKSum
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun S hS => ?_
    have hSF : S ⊆ F := (Finset.mem_powersetCard.mp hS).1
    exact le_trans (Finset.sum_le_sum fun e he => hfg e (hSF he))
      (Finset.le_sup' (fun T => ∑ e ∈ T, g e) hS)
  · exact le_rfl

lemma topKSum_le_card_mul_max {α : Type*} [DecidableEq α] {F : Finset α} {f : α → ℝ} {M : ℝ}
    (hM_nn : 0 ≤ M) (hfM : ∀ e ∈ F, f e ≤ M) (r : ℕ) :
    topKSum F f r ≤ (r : ℝ) * M := by
  unfold topKSum
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun S hS => ?_
    rcases Finset.mem_powersetCard.mp hS with ⟨hSF, hcard⟩
    calc ∑ e ∈ S, f e ≤ ∑ _e ∈ S, M := Finset.sum_le_sum fun e he => hfM e (hSF he)
      _ = (S.card : ℝ) * M := by simp
      _ = (r : ℝ) * M := by rw [hcard]
  · positivity

/-- Two-phase budget `B^{2p}(q)` (`eq:two_phase_budget`) parameterized by per-edge ceilings
`gRec, gSh : Sym2 V → ℝ` and reconnection cap `Δrec`. -/
noncomputable def twoPhaseBudget
    (F : Finset (Sym2 V)) (c0 : ℕ) (gRec gSh : Sym2 V → ℝ) (Δrec : ℝ) (q : ℕ) : ℝ :=
  (Finset.range (min q (c0 - 1) + 1)).sup' (by simp) fun r =>
    min (topKSum F gRec r) Δrec + topKSum F gSh (q - r)

/-- **Theorem `thm:two_phase_cumulative`** (`main.tex:907-974`):
For any target-reaching single-edge schedule restoring `q` distinct edges `e_0, ..., e_{q-1} ∈ F`:
1. The number of reconnection steps `r` obeys `r ≤ min q (c_0 - 1)`.
2. The total reconnection gain obeys `∑_{ℓ ∈ ℛ} Γ_w(G_ℓ, e_ℓ) ≤ Δ_w^{rec}(G_0)`.
3. `D_0 - D_tar ≤ A_w(G_q) - A_w(G_0) ≤ B_w^{2p}(q)`.
4. Replacing exact ceilings by topological ceilings gives `B_w^{2p}(q) ≤ B_top^{2p}(q) ≤ q * Γ̄_top`,
   establishing the monotone chain `N_LB^{top} ≤ N_LB^{2p,top} ≤ N_LB^{2p,ex} ≤ q`. -/
theorem two_phase_cumulative_speed_limit
    [Fintype V] [Nonempty V]
    {GH : SimpleGraph V} {F : Finset (Sym2 V)} {w : ℝ → ℝ} {q : ℕ}
    (G : ℕ → SimpleGraph V) (u_e v_e : ℕ → V)
    (gRec gSh gRecTop gShTop : Sym2 V → ℝ)
    {A_tar Γbar_top : ℝ}
    (hw_anti : Antitone (fun m : ℕ => w (m : ℝ)))
    (hw_nonneg : ∀ m : ℕ, 0 ≤ w (m : ℝ)) (hw_le1 : ∀ m : ℕ, w (m : ℝ) ≤ 1)
    (hstep_def : ∀ ℓ < q, G (ℓ + 1) = addEdge (G ℓ) (u_e ℓ) (v_e ℓ))
    (hne_uv : ∀ ℓ < q, u_e ℓ ≠ v_e ℓ)
    (hmem_F : ∀ ℓ < q, s(u_e ℓ, v_e ℓ) ∈ F)
    (hinj_e : Set.InjOn (fun ℓ => s(u_e ℓ, v_e ℓ)) (Finset.range q : Set ℕ))
    (hsub_H : ∀ ℓ ≤ q, G ℓ ≤ GH)
    (hgRec : ∀ ℓ < q, (G ℓ).edist (u_e ℓ) (v_e ℓ) = ⊤ →
      P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ gRec s(u_e ℓ, v_e ℓ))
    (hgSh : ∀ ℓ < q, (G ℓ).edist (u_e ℓ) (v_e ℓ) < ⊤ →
      P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ gSh s(u_e ℓ, v_e ℓ))
    (hgRec_le : ∀ e ∈ F, gRec e ≤ gRecTop e)
    (hgSh_le : ∀ e ∈ F, gSh e ≤ gShTop e)
    (hΓbar_pos : 0 < Γbar_top)
    (hΓbar_rec : ∀ e ∈ F, gRecTop e ≤ Γbar_top)
    (hΓbar_sh : ∀ e ∈ F, gShTop e ≤ Γbar_top)
    (hreach : A_tar ≤ P.aggResponse (G q) w) :
    letI := Classical.decRel (G 0).Reachable
    let c0 := Fintype.card (G 0).ConnectedComponent
    let D_req := P.deficit GH (G 0) w - (P.aggResponse GH w - A_tar)
    D_req ≤ twoPhaseBudget F c0 gRec gSh (P.recBudget GH (G 0) w) q ∧
    twoPhaseBudget F c0 gRec gSh (P.recBudget GH (G 0) w) q
      ≤ twoPhaseBudget F c0 gRecTop gShTop (P.recBudgetTop (G 0)) q ∧
    twoPhaseBudget F c0 gRecTop gShTop (P.recBudgetTop (G 0)) q ≤ (q : ℝ) * Γbar_top ∧
    Nat.ceil (D_req / Γbar_top) ≤ q := by
  classical
  intro c0 D_req
  -- Partition `Finset.range q` into reconnection steps `ℛ` and shortcut steps `𝒮`.
  let ℛ : Finset ℕ := (Finset.range q).filter fun ℓ => (G ℓ).edist (u_e ℓ) (v_e ℓ) = ⊤
  let 𝒮 : Finset ℕ := (Finset.range q).filter fun ℓ => (G ℓ).edist (u_e ℓ) (v_e ℓ) < ⊤
  have hpart_disj : Disjoint ℛ 𝒮 := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; exact lt_irrefl ⊤ e2
  have hpart_union : ℛ ∪ 𝒮 = Finset.range q := by
    ext ℓ
    simp only [ℛ, 𝒮, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases ht : (G ℓ).edist (u_e ℓ) (v_e ℓ) = ⊤
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr ⟨h, lt_top_iff_ne_top.mpr ht⟩
  have hcard_sum : ℛ.card + 𝒮.card = q := by
    rw [← Finset.card_union_of_disjoint hpart_disj, hpart_union, Finset.card_range]
  -- Step 1: `ℛ.card ≤ c0 - 1` by tracking `Fintype.card (G ℓ).ConnectedComponent`.
  have hcomp_bound : ∀ m ≤ q,
      Fintype.card (G m).ConnectedComponent + ((Finset.range m).filter fun ℓ =>
        (G ℓ).edist (u_e ℓ) (v_e ℓ) = ⊤).card
      ≤ Fintype.card (G 0).ConnectedComponent := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < q := Nat.lt_of_succ_le hm
      have ih' := ih (Nat.le_of_lt hk_lt)
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases ht : (G k).edist (u_e k) (v_e k) = ⊤
      · rw [if_pos ht, Finset.card_insert_of_notMem (by simp)]
        have hnotr : ¬ (G k).Reachable (u_e k) (v_e k) := fun hr =>
          (SimpleGraph.edist_ne_top_iff_reachable.mpr hr) ht
        have hlt_c : Fintype.card (G (k + 1)).ConnectedComponent <
            Fintype.card (G k).ConnectedComponent := by
          rw [hstep_def k hk_lt]
          exact card_connectedComponent_addEdge_lt (G k) hnotr
        omega
      · rw [if_neg ht]
        have hle_c : Fintype.card (G (k + 1)).ConnectedComponent ≤
            Fintype.card (G k).ConnectedComponent := by
          rw [hstep_def k hk_lt]
          exact card_connectedComponent_addEdge_le (G k) (u_e k) (v_e k)
        omega
  have hc_pos_q : 1 ≤ Fintype.card (G q).ConnectedComponent := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    exact Fintype.card_pos_iff.mpr ⟨(G q).connectedComponentMk v0⟩
  have hR_le_c0 : ℛ.card ≤ c0 - 1 := by
    have h := hcomp_bound q le_rfl
    change Fintype.card (G q).ConnectedComponent + ℛ.card ≤ c0 at h
    omega
  have hR_le_min : ℛ.card ≤ min q (c0 - 1) := le_min (by omega) hR_le_c0
  -- Step 2: Total reconnection gain `≤ recBudget GH (G 0) w`.
  have hmono_chain : ∀ a b, a ≤ b → b ≤ q → G a ≤ G b := by
    intro a b hab hbq
    induction b with
    | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hstep_le : G k ≤ G (k + 1) := by
          rw [hstep_def k (Nat.lt_of_succ_le hbq)]; exact le_addEdge _ _ _
        exact le_trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt (Nat.lt_of_succ_le hbq))) hstep_le
  have hrec_budget_le :
      ∑ ℓ ∈ ℛ, P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ P.recBudget GH (G 0) w := by
    -- Express each reconnection step gain as sum over `newlyConnected (G ℓ) (G (ℓ + 1))`.
    have hrew : ∑ ℓ ∈ ℛ, P.repairGain (G ℓ) (G (ℓ + 1)) w
        = ∑ ℓ ∈ ℛ, ∑ k ∈ P.newlyConnected (G ℓ) (G (ℓ + 1)),
            P.π k * evalExt w (pairDist (G (ℓ + 1)) k) := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hlt : ℓ < q := Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1
      have hinf : (G ℓ).edist (u_e ℓ) (v_e ℓ) = ⊤ := (Finset.mem_filter.mp hℓ).2
      rw [hstep_def ℓ hlt]
      exact (P.single_edge_gain_dichotomy (G ℓ) (hne_uv ℓ hlt) w).1 hinf |>.2
    rw [hrew]
    -- Every `k ∈ newlyConnected (G ℓ) (G (ℓ + 1))` has `pairDist (G 0) k = ⊤` and
    -- `evalExt w (pairDist (G (ℓ + 1)) k) ≤ evalExt w (pairDist GH k)`, and sets are pairwise disjoint!
    have hle_each : ∑ ℓ ∈ ℛ, ∑ k ∈ P.newlyConnected (G ℓ) (G (ℓ + 1)),
          P.π k * evalExt w (pairDist (G (ℓ + 1)) k)
        ≤ ∑ ℓ ∈ ℛ, ∑ k ∈ P.newlyConnected (G ℓ) (G (ℓ + 1)),
            P.π k * evalExt w (pairDist GH k) := by
      refine Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun k hk => ?_
      have hlt : ℓ < q := Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1
      have hkΩ := (Finset.mem_filter.mp hk).1
      have hd_le : pairDist GH k ≤ pairDist (G (ℓ + 1)) k := by
        induction k using Sym2.ind with
        | _ x y => exact edist_anti_graph (hsub_H (ℓ + 1) hlt) x y
      have hfin_next := (Finset.mem_filter.mp hk).2.2
      obtain ⟨n1, hn1⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin_next)
      obtain ⟨nH, hnH⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hd_le hfin_next))
      rw [← hn1, ← hnH, evalExt_nat, evalExt_nat]
      have hle_n : nH ≤ n1 := ENat.natCast_le_natCast.mp (by rw [hnH, hn1]; exact hd_le)
      exact mul_le_mul_of_nonneg_left (hw_anti hle_n) (P.π_nonneg hkΩ)
    -- Pairwise disjointness of `newlyConnected (G ℓ) (G (ℓ + 1))` across `ℓ ∈ ℛ`.
    have hpair_disj : Set.PairwiseDisjoint (ℛ : Set ℕ)
        (fun ℓ => P.newlyConnected (G ℓ) (G (ℓ + 1))) := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have hlt1 : ℓ₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp hℓ₁).1
      have hlt2 : ℓ₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp hℓ₂).1
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hfin1 := (Finset.mem_filter.mp hk1).2.2
        have htop2 := (Finset.mem_filter.mp hk2).2.1
        have hle12 : G (ℓ₁ + 1) ≤ G ℓ₂ := hmono_chain (ℓ₁ + 1) ℓ₂ h12 (Nat.le_of_lt hlt2)
        have hd : pairDist (G ℓ₂) k ≤ pairDist (G (ℓ₁ + 1)) k := by
          induction k using Sym2.ind with
          | _ x y => exact edist_anti_graph hle12 x y
        rw [htop2] at hd
        exact (not_lt_of_ge hd) hfin1
      · have hfin2 := (Finset.mem_filter.mp hk2).2.2
        have htop1 := (Finset.mem_filter.mp hk1).2.1
        have hle21 : G (ℓ₂ + 1) ≤ G ℓ₁ := hmono_chain (ℓ₂ + 1) ℓ₁ h21 (Nat.le_of_lt hlt1)
        have hd : pairDist (G ℓ₁) k ≤ pairDist (G (ℓ₂ + 1)) k := by
          induction k using Sym2.ind with
          | _ x y => exact edist_anti_graph hle21 x y
        rw [htop1] at hd
        exact (not_lt_of_ge hd) hfin2
    have hbiUnion_sub : ℛ.biUnion (fun ℓ => P.newlyConnected (G ℓ) (G (ℓ + 1)))
        ⊆ P.Ω.filter (fun k => pairDist (G 0) k = ⊤) := by
      intro k hk
      rcases Finset.mem_biUnion.mp hk with ⟨ℓ, hℓ, hkℓ⟩
      have hlt : ℓ < q := Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1
      have hkΩ := (Finset.mem_filter.mp hkℓ).1
      have htop_ℓ := (Finset.mem_filter.mp hkℓ).2.1
      have hd : pairDist (G ℓ) k ≤ pairDist (G 0) k := by
        induction k using Sym2.ind with
        | _ x y => exact edist_anti_graph (hmono_chain 0 ℓ (Nat.zero_le ℓ) (Nat.le_of_lt hlt)) x y
      rw [htop_ℓ] at hd
      exact Finset.mem_filter.mpr ⟨hkΩ, top_unique hd⟩
    refine le_trans hle_each ?_
    rw [← Finset.sum_biUnion hpair_disj]
    unfold recBudget
    refine Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub fun k hk _ => ?_
    have hkΩ := (Finset.mem_filter.mp hk).1
    have hw_nn : 0 ≤ evalExt w (pairDist GH k) := by
      cases pairDist GH k with
      | top => exact le_rfl
      | coe n => exact hw_nonneg n
    exact mul_nonneg (P.π_nonneg hkΩ) hw_nn
  -- Step 3: Per-edge top-k bounds for `ℛ` and `𝒮`.
  let edgeOf : ℕ → Sym2 V := fun ℓ => s(u_e ℓ, v_e ℓ)
  have hrec_topk : ∑ ℓ ∈ ℛ, P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ topKSum F gRec ℛ.card := by
    have hle1 : ∑ ℓ ∈ ℛ, P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ ∑ ℓ ∈ ℛ, gRec (edgeOf ℓ) :=
      Finset.sum_le_sum fun ℓ hℓ =>
        hgRec ℓ (Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1) (Finset.mem_filter.mp hℓ).2
    have hinjR : Set.InjOn edgeOf (ℛ : Set ℕ) :=
      hinj_e.mono fun ℓ hℓ => (Finset.mem_filter.mp hℓ).1
    have himg_card : (ℛ.image edgeOf).card = ℛ.card := Finset.card_image_of_injOn hinjR
    have himg_sub : ℛ.image edgeOf ⊆ F := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨ℓ, hℓ, rfl⟩
      exact hmem_F ℓ (Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1)
    have hsum_img : ∑ ℓ ∈ ℛ, gRec (edgeOf ℓ) = ∑ e ∈ ℛ.image edgeOf, gRec e :=
      (Finset.sum_image (f := gRec) (g := edgeOf) fun a ha b hb h => hinjR ha hb h).symm
    rw [hsum_img] at hle1
    exact le_trans hle1 (by simpa [himg_card] using sum_subset_le_topKSum himg_sub gRec)
  have hsh_topk : ∑ ℓ ∈ 𝒮, P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ topKSum F gSh (q - ℛ.card) := by
    have hle1 : ∑ ℓ ∈ 𝒮, P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ ∑ ℓ ∈ 𝒮, gSh (edgeOf ℓ) :=
      Finset.sum_le_sum fun ℓ hℓ =>
        hgSh ℓ (Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1) (Finset.mem_filter.mp hℓ).2
    have hinjS : Set.InjOn edgeOf (𝒮 : Set ℕ) :=
      hinj_e.mono fun ℓ hℓ => (Finset.mem_filter.mp hℓ).1
    have himg_card : (𝒮.image edgeOf).card = q - ℛ.card := by
      rw [Finset.card_image_of_injOn hinjS]; omega
    have himg_sub : 𝒮.image edgeOf ⊆ F := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨ℓ, hℓ, rfl⟩
      exact hmem_F ℓ (Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1)
    have hsum_img : ∑ ℓ ∈ 𝒮, gSh (edgeOf ℓ) = ∑ e ∈ 𝒮.image edgeOf, gSh e :=
      (Finset.sum_image (f := gSh) (g := edgeOf) fun a ha b hb h => hinjS ha hb h).symm
    rw [hsum_img] at hle1
    exact le_trans hle1 (by simpa [himg_card] using sum_subset_le_topKSum himg_sub gSh)
  -- Telescoping total gain.
  have hteles : P.aggResponse (G q) w - P.aggResponse (G 0) w
      = ∑ ℓ ∈ Finset.range q, P.repairGain (G ℓ) (G (ℓ + 1)) w := by
    have hgen : ∀ n : ℕ, P.aggResponse (G n) w - P.aggResponse (G 0) w
        = ∑ ℓ ∈ Finset.range n, P.repairGain (G ℓ) (G (ℓ + 1)) w := by
      intro n; induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; unfold repairGain; ring
    exact hgen q
  have hD_le_B : D_req ≤ twoPhaseBudget F c0 gRec gSh (P.recBudget GH (G 0) w) q := by
    have hD_eq : D_req = A_tar - P.aggResponse (G 0) w := by unfold D_req deficit; ring
    have hsplit : ∑ ℓ ∈ Finset.range q, P.repairGain (G ℓ) (G (ℓ + 1)) w
        = (∑ ℓ ∈ ℛ, P.repairGain (G ℓ) (G (ℓ + 1)) w) +
          (∑ ℓ ∈ 𝒮, P.repairGain (G ℓ) (G (ℓ + 1)) w) := by
      rw [← Finset.sum_union hpart_disj, hpart_union]
    have hle_r : D_req ≤ min (topKSum F gRec ℛ.card) (P.recBudget GH (G 0) w) +
        topKSum F gSh (q - ℛ.card) := by
      have hmin := le_min hrec_topk hrec_budget_le
      linarith
    have hmem_r : ℛ.card ∈ Finset.range (min q (c0 - 1) + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hR_le_min)
    exact le_trans hle_r (Finset.le_sup' (fun r =>
      min (topKSum F gRec r) (P.recBudget GH (G 0) w) + topKSum F gSh (q - r)) hmem_r)
  have hB_ex_le_top :
      twoPhaseBudget F c0 gRec gSh (P.recBudget GH (G 0) w) q
        ≤ twoPhaseBudget F c0 gRecTop gShTop (P.recBudgetTop (G 0)) q := by
    unfold twoPhaseBudget
    refine Finset.sup'_le _ _ fun r hr => ?_
    have h1 := topKSum_mono hgRec_le r
    have h2 := P.recBudget_le_top GH (G 0) hw_le1
    have h3 := topKSum_mono hgSh_le (q - r)
    exact le_trans (add_le_add (min_le_min h1 h2) h3)
      (Finset.le_sup' (fun r =>
        min (topKSum F gRecTop r) (P.recBudgetTop (G 0)) + topKSum F gShTop (q - r)) hr)
  have hB_top_le_q :
      twoPhaseBudget F c0 gRecTop gShTop (P.recBudgetTop (G 0)) q ≤ (q : ℝ) * Γbar_top := by
    unfold twoPhaseBudget
    refine Finset.sup'_le _ _ fun r hr => ?_
    have hr_le_q : r ≤ q := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) (min_le_left _ _)
    have h1 : min (topKSum F gRecTop r) (P.recBudgetTop (G 0)) ≤ (r : ℝ) * Γbar_top :=
      le_trans (min_le_left _ _) (topKSum_le_card_mul_max (le_of_lt hΓbar_pos) hΓbar_rec r)
    have h2 : topKSum F gShTop (q - r) ≤ ((q - r : ℕ) : ℝ) * Γbar_top :=
      topKSum_le_card_mul_max (le_of_lt hΓbar_pos) hΓbar_sh (q - r)
    have hcast : (r : ℝ) + ((q - r : ℕ) : ℝ) = (q : ℝ) := by
      rw [Nat.cast_sub hr_le_q]; ring
    nlinarith
  have hceil : Nat.ceil (D_req / Γbar_top) ≤ q := by
    rw [Nat.ceil_le, div_le_iff₀ hΓbar_pos]
    linarith
  exact ⟨hD_le_B, hB_ex_le_top, hB_top_le_q, hceil⟩

/-! ### Corollary `cor:heterogeneous_knapsack` (`main.tex:976-996`) -/

/-- **Corollary `cor:heterogeneous_knapsack`** (`main.tex:976-996`):
1. Every target-reaching single-edge schedule restoring distinct edges `S ⊆ F` yields a
   feasible point `x ∈ [0, 1]^F` of the fractional covering knapsack LP.
2. Every feasible `x ∈ [0, 1]^F` satisfies `∑ c(e) x_e ≥ D_req / V̄_ex`, where
   `V̄_ex = max_{e ∈ F} Γ̂_w(e) / c(e)`.
3. Strict dominance holds (`∑ c(e) x_e > D_req / V̄_ex`) whenever the maximizing set
   `F^* = {e ∈ F : Γ̂_w(e) / c(e) = V̄_ex}` has `∑_{e ∈ F^*} Γ̂_w(e) < D_req`.
4. (LP optimality of greedy ratio order) If `x^* ∈ [0, 1]^F` is a greedy threshold solution
   at ratio threshold `ρ^* > 0` (`Γ̂(e)/c(e) > ρ^* → x^*_e = 1`, `Γ̂(e)/c(e) < ρ^* → x^*_e = 0`,
   and `∑ Γ̂(e) x^*_e = D_req`), then `∑ c(e) x^*_e ≤ ∑ c(e) x_e` for every feasible `x ∈ [0, 1]^F`! -/
theorem heterogeneous_knapsack_bound
    {α : Type*} [DecidableEq α] (F : Finset α)
    (c Γhat : α → ℝ) {D_req Vbar_ex : ℝ}
    (hc_pos : ∀ e ∈ F, 0 < c e)
    (hΓ_nn : ∀ e ∈ F, 0 ≤ Γhat e)
    (hV_pos : 0 < Vbar_ex)
    (hV_ge : ∀ e ∈ F, Γhat e / c e ≤ Vbar_ex) :
    -- (1)-(2) Domination over single-step ceiling for all feasible `x ∈ [0, 1]^F`
    (∀ x : α → ℝ, (∀ e ∈ F, 0 ≤ x e ∧ x e ≤ 1) →
      D_req ≤ ∑ e ∈ F, Γhat e * x e →
      D_req / Vbar_ex ≤ ∑ e ∈ F, c e * x e) ∧
    -- (3) Strict domination when `F^*` alone cannot cover `D_req`
    ((∑ e ∈ F.filter (fun e => Γhat e / c e = Vbar_ex), Γhat e) < D_req →
      ∀ x : α → ℝ, (∀ e ∈ F, 0 ≤ x e ∧ x e ≤ 1) →
      D_req ≤ ∑ e ∈ F, Γhat e * x e →
      D_req / Vbar_ex < ∑ e ∈ F, c e * x e) ∧
    -- (4) Exact optimality of the greedy ratio-ordered solution
    (∀ (xstar : α → ℝ) (ρstar : ℝ), 0 < ρstar →
      (∀ e ∈ F, 0 ≤ xstar e ∧ xstar e ≤ 1) →
      (∑ e ∈ F, Γhat e * xstar e = D_req) →
      (∀ e ∈ F, ρstar < Γhat e / c e → xstar e = 1) →
      (∀ e ∈ F, Γhat e / c e < ρstar → xstar e = 0) →
      ∀ x : α → ℝ, (∀ e ∈ F, 0 ≤ x e ∧ x e ≤ 1) →
      D_req ≤ ∑ e ∈ F, Γhat e * x e →
      ∑ e ∈ F, c e * xstar e ≤ ∑ e ∈ F, c e * x e) := by
  have hdecomp : ∀ x : α → ℝ,
      ∑ e ∈ F, c e * x e =
        (1 / Vbar_ex) * (∑ e ∈ F, Γhat e * x e) +
        ∑ e ∈ F, (c e - Γhat e / Vbar_ex) * x e := by
    intro x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    field_simp [ne_of_gt hV_pos]; ring
  have hcoef_nn : ∀ e ∈ F, 0 ≤ c e - Γhat e / Vbar_ex := by
    intro e he
    have h := (div_le_iff₀ (hc_pos e he)).mp (hV_ge e he)
    have hdiv : Γhat e / Vbar_ex ≤ c e := (div_le_iff₀ hV_pos).mpr (by linarith)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hcov
    rw [hdecomp x]
    have hrem : 0 ≤ ∑ e ∈ F, (c e - Γhat e / Vbar_ex) * x e :=
      Finset.sum_nonneg fun e he => mul_nonneg (hcoef_nn e he) (hx e he).1
    have hfirst : D_req / Vbar_ex ≤ (1 / Vbar_ex) * ∑ e ∈ F, Γhat e * x e := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hcov (le_of_lt hV_pos)
    linarith
  · intro hFstar_lt x hx hcov
    rw [hdecomp x]
    -- There must exist `e₀ ∈ F \ F^*` with `x e₀ > 0`.
    let Fstar := F.filter (fun e => Γhat e / c e = Vbar_ex)
    let Frest := F.filter (fun e => Γhat e / c e ≠ Vbar_ex)
    have hsplit_F : ∑ e ∈ F, Γhat e * x e =
        (∑ e ∈ Fstar, Γhat e * x e) + (∑ e ∈ Frest, Γhat e * x e) :=
      (Finset.sum_filter_add_sum_filter_not F (fun e => Γhat e / c e = Vbar_ex)
        (fun e => Γhat e * x e)).symm
    have hstar_le : ∑ e ∈ Fstar, Γhat e * x e ≤ ∑ e ∈ Fstar, Γhat e :=
      Finset.sum_le_sum fun e he => by
        have heF := (Finset.mem_filter.mp he).1
        calc Γhat e * x e ≤ Γhat e * 1 := mul_le_mul_of_nonneg_left (hx e heF).2 (hΓ_nn e heF)
          _ = Γhat e := mul_one _
    have hrest_pos : 0 < ∑ e ∈ Frest, Γhat e * x e := by linarith
    obtain ⟨e₀, he₀_rest, he₀_pos⟩ : ∃ e₀ ∈ Frest, 0 < Γhat e₀ * x e₀ := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ e ∈ Frest, Γhat e * x e ≤ 0 := Finset.sum_nonpos hall
      linarith
    have he₀F : e₀ ∈ F := (Finset.mem_filter.mp he₀_rest).1
    have he₀_ne : Γhat e₀ / c e₀ ≠ Vbar_ex := (Finset.mem_filter.mp he₀_rest).2
    have hx₀_pos : 0 < x e₀ := by
      by_contra hle0; push Not at hle0
      have hx0 : x e₀ = 0 := le_antisymm hle0 (hx e₀ he₀F).1
      rw [hx0, mul_zero] at he₀_pos; exact lt_irrefl 0 he₀_pos
    have hcoef_pos : 0 < c e₀ - Γhat e₀ / Vbar_ex := by
      have hlt : Γhat e₀ / c e₀ < Vbar_ex := lt_of_le_of_ne (hV_ge e₀ he₀F) he₀_ne
      have hmul : Γhat e₀ < Vbar_ex * c e₀ := (div_lt_iff₀ (hc_pos e₀ he₀F)).mp hlt
      have hdiv : Γhat e₀ / Vbar_ex < c e₀ := (div_lt_iff₀ hV_pos).mpr (by linarith)
      linarith
    have hrem_pos : 0 < ∑ e ∈ F, (c e - Γhat e / Vbar_ex) * x e :=
      Finset.sum_pos' (fun e he => mul_nonneg (hcoef_nn e he) (hx e he).1)
        ⟨e₀, he₀F, mul_pos hcoef_pos hx₀_pos⟩
    have hfirst : D_req / Vbar_ex ≤ (1 / Vbar_ex) * ∑ e ∈ F, Γhat e * x e := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hcov (le_of_lt hV_pos)
    linarith
  · -- Greedy optimality via dual multiplier `1 / ρstar`:
    intro xstar ρstar hρpos hxstar hcov_eq hhi hlo x hx hcov
    -- For every `e ∈ F`: `(c e - Γhat e / ρstar) * (x e - xstar e) ≥ 0`!
    have hterm : ∀ e ∈ F, 0 ≤ (c e - Γhat e / ρstar) * (x e - xstar e) := by
      intro e he
      rcases lt_trichotomy (Γhat e / c e) ρstar with hlt | heq | hgt
      · have hx0 : xstar e = 0 := hlo e he hlt
        rw [hx0, sub_zero]
        have h1 : Γhat e < ρstar * c e := (div_lt_iff₀ (hc_pos e he)).mp hlt
        have h2 : Γhat e / ρstar < c e := (div_lt_iff₀ hρpos).mpr (by linarith)
        exact mul_nonneg (by linarith) (hx e he).1
      · have hzero : c e - Γhat e / ρstar = 0 := by
          have h1 : Γhat e = ρstar * c e := by
            have := (div_eq_iff (ne_of_gt (hc_pos e he))).mp heq; linarith
          rw [h1, mul_div_cancel_left₀ _ (ne_of_gt hρpos), sub_self]
        rw [hzero, zero_mul]
      · have hx1 : xstar e = 1 := hhi e he hgt
        rw [hx1]
        have h1 : ρstar * c e < Γhat e := (lt_div_iff₀ (hc_pos e he)).mp hgt
        have h2 : c e < Γhat e / ρstar := (lt_div_iff₀ hρpos).mpr (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [(hx e he).2])
    have hsum_nn : 0 ≤ ∑ e ∈ F, (c e - Γhat e / ρstar) * (x e - xstar e) :=
      Finset.sum_nonneg hterm
    have hsum_eq : ∑ e ∈ F, (c e - Γhat e / ρstar) * (x e - xstar e)
        = (∑ e ∈ F, c e * x e - ∑ e ∈ F, c e * xstar e)
          - (1 / ρstar) * (∑ e ∈ F, Γhat e * x e - ∑ e ∈ F, Γhat e * xstar e) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      field_simp [ne_of_gt hρpos]
    rw [hsum_eq, hcov_eq] at hsum_nn
    have hdiff_nn : 0 ≤ (1 / ρstar) * (∑ e ∈ F, Γhat e * x e - D_req) :=
      mul_nonneg (by positivity) (by linarith)
    linarith

/-! ### Proposition `prop:poly_sandwich` (`main.tex:1007-1055`) -/

/-- Simple-graph distance cap: on a finite graph with `n = Fintype.card V` vertices,
every reachable pair `(x, y)` has `G.edist x y ≤ n - 1`. -/
lemma edist_le_card_sub_one [Fintype V] (G : SimpleGraph V) {x y : V}
    (hreach : G.Reachable x y) :
    G.edist x y ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  obtain ⟨p, _⟩ := hreach.exists_walk_length_eq_edist
  let p' := p.toPath
  have hnodup : p'.1.support.Nodup := p'.2.support_nodup
  have hcard : p'.1.support.length ≤ Fintype.card V := hnodup.length_le_card
  have hsupp : p'.1.support.length = p'.1.length + 1 := SimpleGraph.Walk.length_support p'.1
  have hbound : p'.1.length ≤ Fintype.card V - 1 := by omega
  calc G.edist x y ≤ (p'.1.length : ℕ∞) := SimpleGraph.edist_le p'.1
    _ ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr hbound

/-- Finite pre-repair distance cap `h̄_{G_0}(k) = min(h_{G_0}(k), n - 1)` (`main.tex:1011`). -/
noncomputable def polyDistCap [Fintype V] (G0 : SimpleGraph V) (k : Sym2 V) : ℕ :=
  (min (pairDist G0 k) ((Fintype.card V - 1 : ℕ) : ℕ∞)).toNat

/-- Detour-stretch cap `s̄(e) = min(h_{G_0}(u, v) - 1, n - 2)` (`main.tex:1012`). -/
noncomputable def polyDetourCap [Fintype V] (G0 : SimpleGraph V) (u v : V) : ℕ :=
  match G0.edist u v with
  | ⊤ => Fintype.card V - 2
  | (d : ℕ) => min (d - 1) (Fintype.card V - 2)

/-- Healthy-minus-`e` through-`e` distance floor `h_e^{min}(x, y)` (`eq:poly_hmin`). -/
noncomputable def polyThroughMin (GH : SimpleGraph V) (u v : V) (k : Sym2 V) : ℕ∞ :=
  let GHe := GH.deleteEdges {s(u, v)}
  Sym2.lift ⟨fun x y =>
    min (GHe.edist x u + 1 + GHe.edist v y) (GHe.edist x v + 1 + GHe.edist u y),
    fun x y => by
      dsimp only
      rw [SimpleGraph.edist_comm (u := y) (v := u), SimpleGraph.edist_comm (u := v) (v := x),
          SimpleGraph.edist_comm (u := y) (v := v), SimpleGraph.edist_comm (u := u) (v := x)]
      rw [min_comm]
      congr 1 <;> ac_rfl⟩ k

/-- Polynomial-time shortcut candidate set `𝒫_e^{poly}` (`main.tex:1037`). -/
noncomputable def polyShortcutPairs [Fintype V] (GH G0 : SimpleGraph V) (u v : V) :
    Finset (Sym2 V) :=
  P.Ω.filter fun k => polyThroughMin GH u v k < (polyDistCap G0 k : ℕ∞)

/-- Polynomial-time shortcut ceiling `Γ̂_poly^{sh}(e)` (`eq:poly_sh_ceiling`). -/
noncomputable def polyShCeiling [Fintype V] (GH G0 : SimpleGraph V) (u v : V) (w : ℝ → ℝ) : ℝ :=
  if (GH.deleteEdges {s(u, v)}).edist u v = ⊤ then 0
  else
    let Lw := discreteLip (fun m : ℕ => w (m : ℝ))
    ∑ k ∈ P.polyShortcutPairs GH G0 u v,
      P.π k * min
        (evalExt w (polyThroughMin GH u v k) - w (polyDistCap G0 k : ℝ))
        (Lw * (min (polyDetourCap G0 u v)
          (polyDistCap G0 k - (polyThroughMin GH u v k).toNat) : ℕ))

/-- **Proposition `prop:poly_sandwich`** (`main.tex:1007-1055`):
For every reachable state `G` with `G_0 ≤ G ≤ GH \ {e}` (`e = {u, v}`, `u ≠ v`):
1. If `e` acts as a reconnection edge (`h_G(u, v) = ∞`):
   - `h_{G_0}(u, v) = ∞` (so if `h_{G_0}(u, v) < ∞`, no reconnection state exists and `Γ̂^{rec}(e) = 0`),
   - `Γ_w(G, G+e) ≤ Δ_w^{rec}(G_0)`,
   - if `e` is a bridge of `GH` (`h_{GH - e}(u, v) = ∞`), then `Γ_w(G, G+e) ≤ ∑_{k separated by e in GH-e} π_k w(h_{GH}(k))`.
2. If `e` acts as a shortcut edge (`h_G(u, v) < ∞`):
   - `e` cannot be a bridge of `GH` (`h_{GH - e}(u, v) < ∞`),
   - `Γ_w(G, G+e) ≤ Γ̂_poly^{sh}(e)`. -/
theorem poly_sandwich_ceilings
    [Fintype V] {GH G0 G : SimpleGraph V} {u v : V} (hGH_adj : GH.Adj u v)
    (hG0G : G0 ≤ G) (hGGHe : G ≤ GH.deleteEdges {s(u, v)})
    {w : ℝ → ℝ} (hw_anti : Antitone (fun m : ℕ => w (m : ℝ)))
    (hw_nonneg : ∀ m : ℕ, 0 ≤ w (m : ℝ)) (hw_le1 : ∀ m : ℕ, w (m : ℝ) ≤ 1) :
    -- (1) Reconnection regime
    (G.edist u v = ⊤ →
      G0.edist u v = ⊤ ∧
      P.repairGain G (addEdge G u v) w ≤ P.recBudget GH G0 w ∧
      ((GH.deleteEdges {s(u, v)}).edist u v = ⊤ →
        P.repairGain G (addEdge G u v) w ≤
          ∑ k ∈ P.Ω.filter (fun k => pairDist (GH.deleteEdges {s(u, v)}) k = ⊤),
            P.π k * evalExt w (pairDist GH k))) ∧
    -- (2) Shortcut regime
    (G.edist u v < ⊤ →
      (GH.deleteEdges {s(u, v)}).edist u v < ⊤ ∧
      P.repairGain G (addEdge G u v) w ≤ P.polyShCeiling GH G0 u v w) := by
  have huv : u ≠ v := hGH_adj.ne
  set Ge := addEdge G u v
  set GHe := GH.deleteEdges {s(u, v)}
  have hGHe_le_GH : GHe ≤ GH := SimpleGraph.deleteEdges_le _
  have hGe_le_GH : Ge ≤ GH := by
    refine sup_le (le_trans hGGHe hGHe_le_GH) ?_
    intro a b hab
    have hpair : s(a, b) = s(u, v) := hab.1
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hGH_adj
    · exact hGH_adj.symm
  constructor
  · intro hinf
    have hG0_inf : G0.edist u v = ⊤ := by
      have hle := edist_anti_graph hG0G u v
      rw [hinf] at hle
      exact top_unique hle
    have hrec_eq : P.repairGain G Ge w = P.recGain G Ge w :=
      (P.single_edge_gain_dichotomy G huv w).1 hinf |>.2
    have hterm_le : ∀ k ∈ P.newlyConnected G Ge,
        P.π k * evalExt w (pairDist Ge k) ≤ P.π k * evalExt w (pairDist GH k) := by
      intro k hk
      have hkΩ := (Finset.mem_filter.mp hk).1
      have hfin := (Finset.mem_filter.mp hk).2.2
      have hd : pairDist GH k ≤ pairDist Ge k := by
        induction k using Sym2.ind with
        | _ x y => exact edist_anti_graph hGe_le_GH x y
      obtain ⟨n1, hn1⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
      obtain ⟨nH, hnH⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hd hfin))
      rw [← hn1, ← hnH, evalExt_nat, evalExt_nat]
      have hle_n : nH ≤ n1 := ENat.natCast_le_natCast.mp (by rw [hnH, hn1]; exact hd)
      exact mul_le_mul_of_nonneg_left (hw_anti hle_n) (P.π_nonneg hkΩ)
    have hsub_G0 : P.newlyConnected G Ge ⊆ P.Ω.filter (fun k => pairDist G0 k = ⊤) := by
      intro k hk
      have hkΩ := (Finset.mem_filter.mp hk).1
      have htop := (Finset.mem_filter.mp hk).2.1
      have hd : pairDist G k ≤ pairDist G0 k := by
        induction k using Sym2.ind with
        | _ x y => exact edist_anti_graph hG0G x y
      rw [htop] at hd
      exact Finset.mem_filter.mpr ⟨hkΩ, top_unique hd⟩
    have hle_recBudget : P.repairGain G Ge w ≤ P.recBudget GH G0 w := by
      rw [hrec_eq]
      unfold recGain recBudget
      refine le_trans (Finset.sum_le_sum hterm_le)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_G0 fun k hk _ => ?_)
      have hkΩ := (Finset.mem_filter.mp hk).1
      have hw_nn : 0 ≤ evalExt w (pairDist GH k) := by
        cases pairDist GH k with
        | top => exact le_rfl
        | coe n => exact hw_nonneg n
      exact mul_nonneg (P.π_nonneg hkΩ) hw_nn
    refine ⟨hG0_inf, hle_recBudget, ?_⟩
    intro hbridge
    -- Every `k ∈ newlyConnected G Ge` is separated in `GHe` since `G ≤ GHe` and `h_{GHe}(u,v)=⊤`:
    -- Wait: `k` has `h_G(k) = ⊤` and `h_{G+e}(k) < ⊤`. Could `k` be connected in `GHe`?
    -- YES if `e` is a bridge of `GH`, `GHe = GH - e` has two components `A_e` (containing `u`) and
    -- `B_e` (containing `v`). Since `h_{G+e}(x, y) < ⊤` and `h_G(x, y) = ⊤`, by `single_edge_edist_update`
    -- one of `{x, y}` is G-reachable from `u` (hence GHe-reachable from `u`, so in `A_e`) and the
    -- other is G-reachable from `v` (hence GHe-reachable from `v`, so in `B_e`)!
    -- Therefore `x` and `y` CANNOT be GHe-reachable (otherwise `u` and `v` would be GHe-reachable)!
    have hsub_bridge : P.newlyConnected G Ge ⊆ P.Ω.filter (fun k => pairDist GHe k = ⊤) := by
      intro k hk
      have hkΩ := (Finset.mem_filter.mp hk).1
      have htopG := (Finset.mem_filter.mp hk).2.1
      have hfinGe := (Finset.mem_filter.mp hk).2.2
      refine Finset.mem_filter.mpr ⟨hkΩ, ?_⟩
      induction k using Sym2.ind with
      | _ x y =>
        simp only [pairDist_mk] at htopG hfinGe ⊢
        rw [single_edge_edist_update G huv x y, htopG, min_eq_right le_top] at hfinGe
        have hnot_uv : ¬ GHe.Reachable u v := fun hr =>
          (SimpleGraph.edist_ne_top_iff_reachable.mpr hr) hbridge
        suffices hnot_xy : ¬ GHe.Reachable x y from SimpleGraph.edist_eq_top_of_not_reachable hnot_xy
        intro hxy_GHe
        rcases min_lt_iff.mp hfinGe with h1 | h2
        · have hxu : G.Reachable x u := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by
            simp [ht] at h1
          have hvy : G.Reachable v y := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by
            simp [ht] at h1
          exact hnot_uv ((hxu.mono hGGHe).symm.trans (hxy_GHe.trans (hvy.mono hGGHe).symm))
        · have hxv : G.Reachable x v := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by
            simp [ht] at h2
          have huy : G.Reachable u y := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by
            simp [ht] at h2
          exact hnot_uv ((huy.mono hGGHe).trans (hxy_GHe.symm.trans (hxv.mono hGGHe)))
    rw [hrec_eq]
    unfold recGain
    refine le_trans (Finset.sum_le_sum hterm_le)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_bridge fun k hk _ => ?_)
    have hkΩ := (Finset.mem_filter.mp hk).1
    have hw_nn : 0 ≤ evalExt w (pairDist GH k) := by
      cases pairDist GH k with
      | top => exact le_rfl
      | coe n => exact hw_nonneg n
    exact mul_nonneg (P.π_nonneg hkΩ) hw_nn
  · -- (2) Shortcut regime: `G.edist u v < ⊤`.
    intro hfin_uv
    have hGHe_fin : GHe.edist u v < ⊤ :=
      lt_of_le_of_lt (edist_anti_graph hGGHe u v) hfin_uv
    refine ⟨hGHe_fin, ?_⟩
    have hsh_eq : P.repairGain G Ge w = P.shGain G Ge w :=
      (P.single_edge_gain_dichotomy G huv w).2 hfin_uv |>.2
    rw [hsh_eq]
    unfold polyShCeiling
    rw [if_neg (ne_of_lt hGHe_fin)]
    set Lw := discreteLip (fun m : ℕ => w (m : ℝ))
    have hLw_nn : 0 ≤ Lw := discreteLip_nonneg hw_anti hw_nonneg hw_le1
    -- Bound `s_G(e) ≤ polyDetourCap G0 u v`.
    have hs_le : (G.edist u v).toNat - 1 ≤ polyDetourCap G0 u v := by
      have huv_r : G.Reachable u v :=
        SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt hfin_uv)
      have hle_n1 : G.edist u v ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) :=
        edist_le_card_sub_one G huv_r
      obtain ⟨duv, hduv⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin_uv)
      have hduv_le_n1 : duv ≤ Fintype.card V - 1 :=
        ENat.natCast_le_natCast.mp (by rw [hduv]; exact hle_n1)
      have hduv_sub_le : duv - 1 ≤ Fintype.card V - 2 := by omega
      rw [← hduv, ENat.toNat_natCast]
      unfold polyDetourCap
      cases h0 : G0.edist u v with
      | top => exact hduv_sub_le
      | coe d0 =>
        have hle0 : G.edist u v ≤ G0.edist u v := edist_anti_graph hG0G u v
        rw [← hduv, h0] at hle0
        have hduv_le_d0 : duv ≤ d0 := ENat.natCast_le_natCast.mp hle0
        exact le_min (Nat.sub_le_sub_right hduv_le_d0 1) hduv_sub_le
    -- For every `k ∈ finiteImproved G Ge`:
    -- (a) `polyThroughMin GH u v k ≤ pairDist Ge k < pairDist G k ≤ polyDistCap G0 k`,
    -- (b) `k ∈ polyShortcutPairs GH G0 u v`,
    -- (c) termwise bound holds!
    have hpair_ineq : ∀ k ∈ P.finiteImproved G Ge,
        polyThroughMin GH u v k ≤ pairDist Ge k ∧
        pairDist G k ≤ (polyDistCap G0 k : ℕ∞) := by
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨hlt, hfin⟩
      induction k using Sym2.ind with
      | _ x y =>
        simp only [pairDist_mk] at hlt hfin ⊢
        constructor
        · -- `polyThroughMin ≤ Ge.edist x y`
          have hupd := single_edge_edist_update G huv x y
          have hmin_eq : Ge.edist x y =
              min (G.edist x u + 1 + G.edist v y) (G.edist x v + 1 + G.edist u y) := by
            rw [hupd] at hlt ⊢
            rcases le_total (G.edist x y)
                (min (G.edist x u + 1 + G.edist v y) (G.edist x v + 1 + G.edist u y)) with h | h
            · rw [min_eq_left h] at hlt; exact (lt_irrefl _ hlt).elim
            · exact min_eq_right h
          rw [hmin_eq]
          change min (GHe.edist x u + 1 + GHe.edist v y) (GHe.edist x v + 1 + GHe.edist u y) ≤ _
          exact min_le_min
            (add_le_add (add_le_add_left (edist_anti_graph hGGHe x u) 1) (edist_anti_graph hGGHe v y))
            (add_le_add (add_le_add_left (edist_anti_graph hGGHe x v) 1) (edist_anti_graph hGGHe u y))
        · -- `G.edist x y ≤ polyDistCap G0 s(x, y)`
          have hxy_r : G.Reachable x y :=
            SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt hfin)
          have hle_n1 : G.edist x y ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) :=
            edist_le_card_sub_one G hxy_r
          have hle_G0 : G.edist x y ≤ G0.edist x y := edist_anti_graph hG0G x y
          have hle_min : G.edist x y ≤ min (G0.edist x y) ((Fintype.card V - 1 : ℕ) : ℕ∞) :=
            le_min hle_G0 hle_n1
          have hmin_fin : min (G0.edist x y) ((Fintype.card V - 1 : ℕ) : ℕ∞) < ⊤ :=
            lt_of_le_of_lt (min_le_right _ _) (ENat.natCast_lt_top _)
          obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hmin_fin)
          unfold polyDistCap
          simp only [pairDist_mk]
          rw [← hm, ENat.toNat_coe]
          rwa [← hm] at hle_min
    have hsub : P.finiteImproved G Ge ⊆ P.polyShortcutPairs GH G0 u v := by
      intro k hk
      have hkΩ := (Finset.mem_filter.mp hk).1
      have hlt := (Finset.mem_filter.mp hk).2.1
      obtain ⟨h1, h2⟩ := hpair_ineq k hk
      exact Finset.mem_filter.mpr ⟨hkΩ, lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)⟩
    have hdetour := (P.shortcut_detour_stretch_bounds G huv hfin_uv hw_anti hw_nonneg hw_le1
      zero_lt_one).1
    unfold shGain
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_)
    · have hkΩ := (Finset.mem_filter.mp hk).1
      rcases (Finset.mem_filter.mp hk).2 with ⟨hlt, hfin⟩
      obtain ⟨h1, h2⟩ := hpair_ineq k hk
      have hfin' : pairDist Ge k < ⊤ := lt_trans hlt hfin
      have hfin_min : polyThroughMin GH u v k < ⊤ := lt_of_le_of_lt h1 hfin'
      obtain ⟨dG, hdG⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
      obtain ⟨dGe, hdGe⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin')
      obtain ⟨dMin, hdMin⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin_min)
      set dCap := polyDistCap G0 k
      have hMin_le_Ge : dMin ≤ dGe := ENat.natCast_le_natCast.mp (by rw [hdMin, hdGe]; exact h1)
      have hGe_lt_G : dGe < dG := ENat.natCast_lt_natCast.mp (by rw [hdGe, hdG]; exact hlt)
      have hG_le_Cap : dG ≤ dCap := ENat.natCast_le_natCast.mp (by rw [hdG]; exact h2)
      rw [← hdG, ← hdGe, ← hdMin, evalExt_nat, evalExt_nat, evalExt_nat, ENat.toNat_natCast]
      refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (P.π_nonneg hkΩ)
      · have hw1 : w (dGe : ℝ) ≤ w (dMin : ℝ) := hw_anti hMin_le_Ge
        have hw2 : w (dCap : ℝ) ≤ w (dG : ℝ) := hw_anti hG_le_Cap
        linarith
      · have hlip := sub_le_discreteLip_mul hw_nonneg hw_le1 (le_of_lt hGe_lt_G)
        have hdet_k := hdetour k hk
        rw [← hdG, ← hdGe, ENat.toNat_natCast, ENat.toNat_natCast] at hdet_k
        have hdet_nat : dG - dGe ≤ (G.edist u v).toNat - 1 := by
          obtain ⟨duv, hduv⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin_uv)
          have hduv_pos : 1 ≤ duv := by
            by_contra h0; push Not at h0
            have : duv = 0 := by omega
            rw [this, Nat.cast_zero] at hduv
            exact huv (SimpleGraph.edist_eq_zero_iff.mp hduv.symm)
          rw [← hduv, ENat.toNat_natCast] at hdet_k ⊢
          have hr : ((dG - dGe : ℕ) : ℝ) ≤ ((duv - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (le_of_lt hGe_lt_G), Nat.cast_sub hduv_pos, Nat.cast_one]
            exact hdet_k
          exact_mod_cast hr
        have hdiff_le_min : dG - dGe ≤ min (polyDetourCap G0 u v) (dCap - dMin) :=
          le_min (le_trans hdet_nat hs_le) (by omega)
        have hdiff_cast : ((dG - dGe : ℕ) : ℝ) ≤
            ((min (polyDetourCap G0 u v) (dCap - dMin) : ℕ) : ℝ) := by
          exact_mod_cast hdiff_le_min
        exact le_trans hlip (mul_le_mul_of_nonneg_left hdiff_cast hLw_nn)
    · -- Nonnegativity of summands on `polyShortcutPairs GH G0 u v`.
      have hkΩ := (Finset.mem_filter.mp hk).1
      have hlt_cap := (Finset.mem_filter.mp hk).2
      have hfin_min : polyThroughMin GH u v k < ⊤ :=
        lt_of_lt_of_le hlt_cap (le_of_lt (ENat.natCast_lt_top _))
      obtain ⟨dMin, hdMin⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin_min)
      have hMin_le : dMin ≤ polyDistCap G0 k :=
        le_of_lt (ENat.natCast_lt_natCast.mp (by rw [hdMin]; exact hlt_cap))
      rw [← hdMin, evalExt_nat, ENat.toNat_natCast]
      refine mul_nonneg (P.π_nonneg hkΩ) (le_min ?_ ?_)
      · exact sub_nonneg.mpr (hw_anti hMin_le)
      · exact mul_nonneg hLw_nn (Nat.cast_nonneg _)

end DemandPrior

end SelfHealing
