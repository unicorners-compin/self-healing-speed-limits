import SelfHealingSpeedLimits.Trees

/-!
# One Cycle: Exact Shortcut Geometry and Redundancy Value

Formalizes Section 9 (`sec:unicyclic`) of `main.tex`:
- **Theorem `thm:unicyclic_decomposition`**: Exact branch partition `B_0, ..., B_{ℓ-1}`,
  exact tree & unicyclic distances (`eq:unicycle_old_distance`, `eq:unicycle_new_distance`),
  exact improvement criterion `2(j - i) > ℓ`, exact distance reduction `2(j - i) - ℓ`,
  exact `M_e^f(G)`, `R_e(G)`, `Γ_w(G, e)`, and `Γ_w(G, e) ≤ min(M_e^f, L_w R_e)`.
- **Corollary `cor:unicycle_linear_mass`**: Exact `O(ℓ)` suffix-sum evaluation of `M_e^f`
  and `R_e` under product-form demand (`eq:unicycle_M_suffix`, `eq:unicycle_R_suffix`).
- **Theorem `thm:universal_shortcut`**: For any shortcut action `G → G + e`,
  `Γ_∞(G, e) = max_{r ∈ ℕ} Φ_{G,e}(r) ≤ M_e^f(G)`, with equality iff all positive-mass
  shortcut intervals `[h_{G+e}(k), h_G(k))` share a common integer threshold.
- **Corollary `cor:unicycle_depth_convolution`**: Exact depth-histogram convolution formula
  for `Φ_{G,e}(r)` (`eq:unicycle_overlap_convolution`).
- **Proposition `prop:unicycle_edge_dichotomy`**: Bridge–cycle failure dichotomy and exact
  redundancy recoverability value `RV_∞(H, e) = D_∞(H - e) = Γ_∞(H - e, e) = max_r Φ_{H-e,e}(r)`.
-/

namespace SelfHealing

open Finset BigOperators SimpleGraph

namespace DemandPrior

variable {V : Type*} [DecidableEq V] (P : DemandPrior V)

/-! ### Theorem `thm:universal_shortcut` (`main.tex:1542-1570`) -/

/-- Shortcut interval-overlap profile `Φ_{G,e}(r) = ∑_{k ∈ ℱ_e(G)} π_k 1{h_{G+e}(k) ≤ r < h_G(k)}`
(`def:shortcut_overlap`, `eq:shortcut_overlap`). -/
noncomputable def shortcutOverlap (G : SimpleGraph V) (u v : V) (r : ℝ) : ℝ :=
  ∑ k ∈ P.finiteImproved G (addEdge G u v),
    if ¬ ltENat r (pairDist (addEdge G u v) k) ∧ ltENat r (pairDist G k) then P.π k else 0

/-- For any shortcut action (`G.edist u v < ⊤`), `τ_G(r) - τ_{G+e}(r) = Φ_{G,e}(r)` for every `r : ℝ`. -/
lemma tail_diff_eq_shortcutOverlap
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hfin_uv : G.edist u v < ⊤) (r : ℝ) :
    P.tail G r - P.tail (addEdge G u v) r = P.shortcutOverlap G u v r := by
  have hC_empty : P.newlyConnected G (addEdge G u v) = ∅ :=
    (P.single_edge_gain_dichotomy G huv (fun _ => 0)).2 hfin_uv |>.1
  unfold tail shortcutOverlap finiteImproved
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hd_le : pairDist (addEdge G u v) k ≤ pairDist G k := by
    induction k using Sym2.ind with | _ x y => exact edist_anti_graph (le_addEdge G u v) x y
  by_cases hlt : pairDist (addEdge G u v) k < pairDist G k
  · by_cases hfin : pairDist G k < ⊤
    · simp only [hlt, hfin, and_self, ↓reduceIte]
      by_cases h1 : ltENat r (pairDist G k) <;> by_cases h2 : ltENat r (pairDist (addEdge G u v) k)
      · simp [h1, h2]
      · simp [h1, h2]
      · exact False.elim (h1 (ltENat_mono hd_le h2))
      · simp [h1, h2]
    · have htop : pairDist G k = ⊤ := top_unique (le_of_not_gt hfin)
      have hlt_top : pairDist (addEdge G u v) k < ⊤ := htop ▸ hlt
      have hmem : k ∈ P.newlyConnected G (addEdge G u v) := Finset.mem_filter.mpr ⟨hk, htop, hlt_top⟩
      rw [hC_empty] at hmem
      exact False.elim (Finset.notMem_empty k hmem)
  · have heq : pairDist (addEdge G u v) k = pairDist G k := le_antisymm hd_le (le_of_not_gt hlt)
    by_cases h1 : ltENat r (pairDist G k) <;> simp [heq, hlt, h1]

/-- **Theorem `thm:universal_shortcut`** (`main.tex:1553-1570`):
For every shortcut action `e = {u, v}` (`u ≠ v`, `h_G(u, v) < ∞`) on a finite graph:
1. `Γ_∞(G, e) = max_{r ∈ ℕ, r ≤ n} Φ_{G,e}(r)` (attained at a nonnegative integer `r`).
2. `Γ_∞(G, e) ≤ M_e^f(G)`.
3. `Γ_∞(G, e) = M_e^f(G)` iff there exists a common integer threshold `r : ℕ` lying in every
   shortcut interval `[h_{G+e}(k), h_G(k))` for `k ∈ ℱ_e(G)`. -/
theorem exact_universal_shortcut_gain
    [Fintype V] (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hfin_uv : G.edist u v < ⊤) :
    let Ge := addEdge G u v
    let Γ_inf := sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G Ge W.w))
    let maxPhi := (Finset.range (Fintype.card V + 1)).sup' (by simp) (fun r : ℕ => P.shortcutOverlap G u v r)
    Γ_inf = maxPhi ∧
    Γ_inf ≤ P.massFin G Ge ∧
    (Γ_inf = P.massFin G Ge ↔
      ∃ r : ℕ, ∀ k ∈ P.finiteImproved G Ge,
        pairDist Ge k ≤ (r : ℕ∞) ∧ (r : ℕ∞) < pairDist G k) := by
  intro Ge Γ_inf maxPhi
  have hΓ_eq : Γ_inf = sSup (Set.range (fun r : ℝ => P.shortcutOverlap G u v r)) := by
    change sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G Ge W.w)) = _
    rw [P.worst_profile_action_gain (le_addEdge G u v)]
    congr 1; ext x; simp [P.tail_diff_eq_shortcutOverlap G huv hfin_uv]
  have hPhi_zero_neg : ∀ r : ℝ, r < 0 → P.shortcutOverlap G u v r = 0 := by
    intro r hr
    unfold shortcutOverlap
    refine Finset.sum_eq_zero fun k _ => ?_
    have hlt : ltENat r (pairDist (addEdge G u v) k) := by
      cases h : pairDist (addEdge G u v) k with
      | top => trivial
      | coe d =>
        rw [ltENat_nat]
        have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        linarith
    simp [hlt]
  have hPhi_zero_ge : ∀ r : ℝ, (Fintype.card V : ℝ) ≤ r → P.shortcutOverlap G u v r = 0 := by
    intro r hr
    unfold shortcutOverlap
    refine Finset.sum_eq_zero fun k hk => ?_
    have hfin := (Finset.mem_filter.mp hk).2.2
    have hle_n : pairDist G k ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
      induction k using Sym2.ind with
      | _ x y =>
        simp only [pairDist_mk] at hfin ⊢
        exact edist_le_card_sub_one G (SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt hfin))
    have hnot_lt : ¬ ltENat r (pairDist G k) := by
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
      have hd_le : d ≤ Fintype.card V - 1 := ENat.natCast_le_natCast.mp (by rw [hd]; exact hle_n)
      rw [← hd, ltENat_nat]
      have : (d : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Nat.le_trans hd_le (Nat.sub_le _ _)
      linarith
    simp [hnot_lt]
  have hPhi_nn : ∀ r : ℝ, 0 ≤ P.shortcutOverlap G u v r := fun r =>
    Finset.sum_nonneg fun k hk => by
      split_ifs <;> linarith [P.π_nonneg (Finset.mem_filter.mp hk).1]
  have hPhi_le_mass : ∀ r : ℝ, P.shortcutOverlap G u v r ≤ P.massFin G Ge := fun r => by
    unfold shortcutOverlap massFin
    refine Finset.sum_le_sum fun k hk => ?_
    split_ifs <;> linarith [P.π_nonneg (Finset.mem_filter.mp hk).1]
  have hbdd : BddAbove (Set.range (fun r : ℝ => P.shortcutOverlap G u v r)) :=
    ⟨P.massFin G Ge, by rintro _ ⟨r, rfl⟩; exact hPhi_le_mass r⟩
  have hEq : Γ_inf = maxPhi := by
    rw [hΓ_eq]
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨r, rfl⟩
      dsimp only
      by_cases hneg : r < 0
      · rw [hPhi_zero_neg r hneg]
        exact le_trans (hPhi_nn 0)
          (Finset.le_sup' (fun m : ℕ => P.shortcutOverlap G u v (m : ℝ)) (by simp : 0 ∈ Finset.range (Fintype.card V + 1)))
      · push Not at hneg
        by_cases hbig : (Fintype.card V : ℝ) ≤ r
        · rw [hPhi_zero_ge r hbig]
          exact le_trans (hPhi_nn 0)
            (Finset.le_sup' (fun m : ℕ => P.shortcutOverlap G u v (m : ℝ)) (by simp : 0 ∈ Finset.range (Fintype.card V + 1)))
        · push Not at hbig
          set m : ℕ := Nat.floor r
          have hm_le : (m : ℝ) ≤ r := Nat.floor_le hneg
          have hr_lt : r < (m : ℝ) + 1 := Nat.lt_floor_add_one r
          have hm_lt : m < Fintype.card V + 1 := by
            have : (m : ℝ) < (Fintype.card V : ℝ) := lt_of_le_of_lt hm_le hbig
            have : m < Fintype.card V := by exact_mod_cast this
            omega
          have hconst : P.shortcutOverlap G u v r = P.shortcutOverlap G u v (m : ℝ) := by
            rw [← P.tail_diff_eq_shortcutOverlap G huv hfin_uv r,
                ← P.tail_diff_eq_shortcutOverlap G huv hfin_uv (m : ℝ)]
            rw [P.tail_eq_on_unit_interval G (m : ℤ) (by exact_mod_cast hm_le) (by exact_mod_cast hr_lt),
                P.tail_eq_on_unit_interval (addEdge G u v) (m : ℤ) (by exact_mod_cast hm_le) (by exact_mod_cast hr_lt)]
            simp
          rw [hconst]
          exact Finset.le_sup' (fun m : ℕ => P.shortcutOverlap G u v (m : ℝ)) (Finset.mem_range.mpr hm_lt)
    · refine Finset.sup'_le _ _ fun m _ => ?_
      exact le_csSup hbdd ⟨(m : ℝ), rfl⟩
  have hLe : Γ_inf ≤ P.massFin G Ge := by
    rw [hEq]
    exact Finset.sup'_le _ _ fun m _ => hPhi_le_mass (m : ℝ)
  have hint_iff : ∀ (r : ℕ) (k : Sym2 V),
      (¬ ltENat (r : ℝ) (pairDist Ge k) ∧ ltENat (r : ℝ) (pairDist G k)) ↔
        (pairDist Ge k ≤ (r : ℕ∞) ∧ (r : ℕ∞) < pairDist G k) := by
    intro r k
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · cases h : pairDist Ge k with
        | top => rw [h] at h1; exact False.elim (h1 trivial)
        | coe d =>
          rw [h, ltENat_nat, not_lt] at h1
          exact ENat.natCast_le_natCast.mpr (by exact_mod_cast h1)
      · cases h : pairDist G k with
        | top => exact ENat.natCast_lt_top r
        | coe d =>
          rw [h, ltENat_nat] at h2
          exact ENat.natCast_lt_natCast.mpr (by exact_mod_cast h2)
    · rintro ⟨h1, h2⟩
      constructor
      · cases h : pairDist Ge k with
        | top => rw [h] at h1; exact (ENat.natCast_ne_top r (top_unique h1)).elim
        | coe d =>
          rw [h] at h1
          have hd : d ≤ r := ENat.natCast_le_natCast.mp h1
          rw [ltENat_nat, not_lt]; exact_mod_cast hd
      · cases h : pairDist G k with
        | top => trivial
        | coe d =>
          rw [h] at h2
          have hd : r < d := ENat.natCast_lt_natCast.mp h2
          rw [ltENat_nat]; exact_mod_cast hd
  refine ⟨hEq, hLe, ?_⟩
  constructor
  · intro heq
    rw [hEq] at heq
    obtain ⟨r, _, hr_eq⟩ := Finset.exists_mem_eq_sup' (by simp : (Finset.range (Fintype.card V + 1)).Nonempty)
      (fun m : ℕ => P.shortcutOverlap G u v (m : ℝ))
    refine ⟨r, fun k hk => ?_⟩
    have hsum_eq : P.shortcutOverlap G u v (r : ℝ) = P.massFin G Ge := by linarith
    by_contra hnot
    have hnot' : ¬ (¬ ltENat (r : ℝ) (pairDist Ge k) ∧ ltENat (r : ℝ) (pairDist G k)) :=
      fun h => hnot ((hint_iff r k).mp h)
    have hlt_strict : P.shortcutOverlap G u v (r : ℝ) < P.massFin G Ge := by
      unfold shortcutOverlap massFin
      refine Finset.sum_lt_sum (fun j hj => ?_) ⟨k, hk, ?_⟩
      · split_ifs <;> linarith [P.π_nonneg (Finset.mem_filter.mp hj).1]
      · simp only [Ge] at hnot'
        simp only [hnot', ↓reduceIte]
        exact P.hπ_pos k (Finset.mem_filter.mp hk).1
    linarith
  · rintro ⟨r, hr⟩
    have hPhi_eq : P.shortcutOverlap G u v (r : ℝ) = P.massFin G Ge := by
      unfold shortcutOverlap massFin
      refine Finset.sum_congr rfl fun k hk => ?_
      have hcond := (hint_iff r k).mpr (hr k hk)
      simp only [Ge] at hcond
      simp [hcond]
    have hge : P.massFin G Ge ≤ Γ_inf := by
      rw [hΓ_eq, ← hPhi_eq]
      exact le_csSup hbdd ⟨(r : ℝ), rfl⟩
    exact le_antisymm hLe hge

/-! ### Unicyclic Branch Decomposition (`thm:unicyclic_decomposition`) -/

/-- Helper: in any simple path `p : G.Walk a b`, the start vertex `a` does not appear in
`p.support.tail`. -/
lemma not_mem_support_tail_of_isPath {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) : a ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons _ _ =>
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons] at hnd
    exact (List.nodup_cons.mp hnd).1

/-- A unicyclic shortcut structure: a tree `G` containing an injective path `v : Fin ℓ → V`
(`ℓ ≥ 3`), together with the cycle-closing edge `e = {v 0, v (ℓ - 1)}` producing `H = G + e`. -/
structure UnicyclicSetup (V : Type*) [DecidableEq V] where
  G : SimpleGraph V
  hG_tree : G.IsTree
  ℓ : ℕ
  hℓ : 3 ≤ ℓ
  v : Fin ℓ → V
  hv_inj : Function.Injective v
  hv_adj : ∀ i : ℕ, (hi : i + 1 < ℓ) → G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)

namespace UnicyclicSetup

variable {V : Type*} [DecidableEq V] (U : UnicyclicSetup V)

/-- Endpoint `v_0` of the failed cycle edge `e`. -/
def v0 : V := U.v ⟨0, by have := U.hℓ; omega⟩

/-- Endpoint `v_{ℓ-1}` of the failed cycle edge `e`. -/
def vLast : V := U.v ⟨U.ℓ - 1, by have := U.hℓ; omega⟩

lemma v0_ne_vLast : U.v0 ≠ U.vLast := by
  intro h
  have := U.hv_inj h
  simp only [Fin.mk.injEq] at this
  have := U.hℓ
  omega

/-- The healthy unicyclic graph `H = G + {v_0, v_{ℓ-1}}`. -/
def H : SimpleGraph V := addEdge U.G U.v0 U.vLast

/-- The `ℓ - 1` path edges of the detour path `P_e = (v_0, ..., v_{ℓ-1})`. -/
def pathEdges : Set (Sym2 V) :=
  {e | ∃ (i : ℕ) (hi : i + 1 < U.ℓ), e = s(U.v ⟨i, by omega⟩, U.v ⟨i + 1, hi⟩)}

/-- The branch forest `G \ E(P_e)`. -/
def branchForest : SimpleGraph V := U.G.deleteEdges U.pathEdges

lemma branchForest_le : U.branchForest ≤ U.G := SimpleGraph.deleteEdges_le _

/-- Branch component `B_i = {x : V | branchForest.Reachable x (v i)}`. -/
noncomputable def branch [Fintype V] (i : Fin U.ℓ) : Finset V :=
  letI := Classical.decRel U.branchForest.Reachable
  Finset.univ.filter fun x => U.branchForest.Reachable x (U.v i)

/-- Branch depth `a_i(x) = G.dist x (v i)`. -/
noncomputable def depth (i : Fin U.ℓ) (x : V) : ℕ :=
  (U.G.edist x (U.v i)).toNat

/-- Explicit path walk along `P_e` from `v i` to `v (i + d)` by structural recursion on `d`. -/
def pathWalk (U : UnicyclicSetup V) : ∀ (d i : ℕ) (hd : i + d < U.ℓ),
    U.G.Walk (U.v ⟨i, by omega⟩) (U.v ⟨i + d, hd⟩)
  | 0, i, _ => SimpleGraph.Walk.nil
  | k + 1, i, hd =>
    have hi1 : i + 1 < U.ℓ := by omega
    SimpleGraph.Walk.cons (U.hv_adj i hi1)
      ((pathWalk U k (i + 1) (by omega)).copy rfl (by congr 1; exact Fin.ext (by dsimp; omega)))

lemma pathWalk_length (U : UnicyclicSetup V) : ∀ (d i : ℕ) (hd : i + d < U.ℓ),
    (U.pathWalk d i hd).length = d
  | 0, _, _ => rfl
  | k + 1, i, hd => by
    simp [pathWalk, pathWalk_length U k (i + 1) (by omega)]

lemma pathWalk_support_subset (U : UnicyclicSetup V) : ∀ (d i : ℕ) (hd : i + d < U.ℓ),
    ∀ w ∈ (U.pathWalk d i hd).support,
      ∃ (t : ℕ) (ht : t < U.ℓ), i ≤ t ∧ t ≤ i + d ∧ w = U.v ⟨t, ht⟩
  | 0, i, hd, w, hw => by
    simp only [pathWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact ⟨i, hd, le_rfl, le_rfl, hw⟩
  | k + 1, i, hd, w, hw => by
    simp only [pathWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨i, by omega, le_rfl, by omega, rfl⟩
    · obtain ⟨t, ht, h1, h2, rfl⟩ := pathWalk_support_subset U k (i + 1) (by omega) w hw'
      exact ⟨t, ht, by omega, by omega, rfl⟩

lemma pathWalk_isPath (U : UnicyclicSetup V) : ∀ (d i : ℕ) (hd : i + d < U.ℓ),
    (U.pathWalk d i hd).IsPath
  | 0, _, _ => SimpleGraph.Walk.IsPath.nil
  | k + 1, i, hd => by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [pathWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      List.nodup_cons]
    refine ⟨?_, (pathWalk_isPath U k (i + 1) (by omega)).support_nodup⟩
    intro hmem
    obtain ⟨t, ht, h1, _, heq⟩ := pathWalk_support_subset U k (i + 1) (by omega) _ hmem
    have hfin := U.hv_inj heq
    simp only [Fin.mk.injEq] at hfin
    omega

lemma pathWalk_first_edge (U : UnicyclicSetup V) (d i : ℕ) (hd : i + (d + 1) < U.ℓ) :
    s(U.v ⟨i, by omega⟩, U.v ⟨i + 1, by omega⟩) ∈ (U.pathWalk (d + 1) i hd).edges := by
  simp [pathWalk]

/-- Convenience wrapper `pathSubwalk i j` for `i ≤ j < ℓ`. -/
def pathSubwalk (i j : ℕ) (hij : i ≤ j) (hj : j < U.ℓ) :
    U.G.Walk (U.v ⟨i, by omega⟩) (U.v ⟨j, hj⟩) :=
  (U.pathWalk (j - i) i (by omega)).copy rfl (by congr 1; exact Fin.ext (by dsimp; omega))

lemma pathSubwalk_length (i j : ℕ) (hij : i ≤ j) (hj : j < U.ℓ) :
    (U.pathSubwalk i j hij hj).length = j - i := by
  simp [pathSubwalk, pathWalk_length]

lemma pathSubwalk_isPath (i j : ℕ) (hij : i ≤ j) (hj : j < U.ℓ) :
    (U.pathSubwalk i j hij hj).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  simp only [pathSubwalk, SimpleGraph.Walk.support_copy]
  exact (U.pathWalk_isPath (j - i) i (by omega)).support_nodup

lemma pathSubwalk_support_subset (i j : ℕ) (hij : i ≤ j) (hj : j < U.ℓ) :
    ∀ w ∈ (U.pathSubwalk i j hij hj).support,
      ∃ (t : ℕ) (ht : t < U.ℓ), i ≤ t ∧ t ≤ j ∧ w = U.v ⟨t, ht⟩ := by
  intro w hw
  simp only [pathSubwalk, SimpleGraph.Walk.support_copy] at hw
  obtain ⟨t, ht, h1, h2, rfl⟩ := U.pathWalk_support_subset (j - i) i (by omega) w hw
  exact ⟨t, ht, h1, by omega, rfl⟩

/-- No two distinct cycle vertices `v i, v j` (`i ≠ j`) are reachable in `branchForest`. -/
lemma not_branchForest_reachable_cycle {i j : Fin U.ℓ} (hij : i ≠ j) :
    ¬ U.branchForest.Reachable (U.v i) (U.v j) := by
  wlog hlt : i.1 < j.1 generalizing i j
  · intro hr
    exact this hij.symm (by omega) hr.symm
  intro hr
  obtain ⟨p⟩ := hr
  let p' : U.branchForest.Path (U.v i) (U.v j) := p.toPath
  let pG : U.G.Path (U.v i) (U.v j) :=
    ⟨p'.1.map (SimpleGraph.Hom.ofLE U.branchForest_le),
     p'.2.map (f := SimpleGraph.Hom.ofLE U.branchForest_le) Function.injective_id⟩
  -- Build the `pathWalk` directly with `d + 1 = j.1 - i.1`!
  set d := j.1 - i.1 - 1
  have hd_eq : i.1 + (d + 1) = j.1 := by omega
  let wWalk : U.G.Walk (U.v i) (U.v j) :=
    (U.pathWalk (d + 1) i.1 (by omega)).copy (by congr 1) (by congr 1; ext; exact hd_eq)
  have hwPath : wWalk.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [wWalk, SimpleGraph.Walk.support_copy]
    exact (U.pathWalk_isPath (d + 1) i.1 (by omega)).support_nodup
  let q : U.G.Path (U.v i) (U.v j) := ⟨wWalk, hwPath⟩
  have huniq : pG = q := U.hG_tree.isAcyclic.path_unique pG q
  have hfirst_edge : s(U.v i, U.v ⟨i.1 + 1, by omega⟩) ∈ q.1.edges := by
    simp only [q, wWalk, SimpleGraph.Walk.edges_copy]
    exact U.pathWalk_first_edge d i.1 (by omega)
  rw [← huniq] at hfirst_edge
  simp only [pG, SimpleGraph.Walk.edges_map] at hfirst_edge
  rcases List.mem_map.mp hfirst_edge with ⟨e0, he0_mem, he0_eq⟩
  have he0_br : e0 ∈ U.branchForest.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet _ he0_mem
  have he0_not : e0 ∉ U.pathEdges := by
    simp only [branchForest, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff] at he0_br
    exact he0_br.2
  have he0_is : e0 = s(U.v i, U.v ⟨i.1 + 1, by omega⟩) := by simpa using he0_eq
  exact he0_not (he0_is ▸ ⟨i.1, by omega, rfl⟩)

/-- A walk in `branchForest` starting from `v i` never visits any other cycle vertex `v j` (`j ≠ i`). -/
lemma branchForest_walk_avoids_other_cycle {i j : Fin U.ℓ} (hij : j ≠ i) {x : V}
    (p : U.branchForest.Walk x (U.v i)) : U.v j ∉ p.support := by
  intro hmem
  have hr : U.branchForest.Reachable (U.v j) (U.v i) :=
    SimpleGraph.Walk.reachable (p.dropUntil (U.v j) hmem)
  exact U.not_branchForest_reachable_cycle hij hr

/-- Branches `B_0, ..., B_{ℓ-1}` are pairwise disjoint. -/
lemma branch_disjoint [Fintype V] {i j : Fin U.ℓ} (hij : i ≠ j) :
    Disjoint (U.branch i) (U.branch j) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have r1 : U.branchForest.Reachable x (U.v i) := (Finset.mem_filter.mp hxi).2
  have r2 : U.branchForest.Reachable x (U.v j) := (Finset.mem_filter.mp hxj).2
  exact U.not_branchForest_reachable_cycle hij (r1.symm.trans r2)

/-- Every vertex `x : V` belongs to some branch `B_i` (`i : Fin U.ℓ`). -/
lemma exists_branch_mem [Fintype V] (x : V) : ∃ i : Fin U.ℓ, x ∈ U.branch i := by
  classical
  obtain ⟨p⟩ := U.hG_tree.connected x U.v0
  have hfind : ∀ {a b : V} (q : U.G.Walk a b), b = U.v0 →
      ∃ (i : Fin U.ℓ), U.branchForest.Reachable a (U.v i) := by
    intro a b q hb
    induction q with
    | nil =>
      subst hb
      exact ⟨⟨0, by have := U.hℓ; omega⟩, SimpleGraph.Reachable.refl _⟩
    | @cons a b c hadj rest ih =>
      by_cases ha : ∃ i : Fin U.ℓ, a = U.v i
      · obtain ⟨i, rfl⟩ := ha
        exact ⟨i, SimpleGraph.Reachable.refl _⟩
      · obtain ⟨i, hi⟩ := ih hb
        have hnot_path : s(a, b) ∉ U.pathEdges := by
          rintro ⟨t, ht, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact ha ⟨⟨t, by omega⟩, rfl⟩
          · exact ha ⟨⟨t + 1, ht⟩, rfl⟩
        have hadj_br : U.branchForest.Adj a b := ⟨hadj, fun h => hnot_path h.1⟩
        exact ⟨i, hadj_br.reachable.trans hi⟩
  obtain ⟨i, hi⟩ := hfind p rfl
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hi⟩⟩

/-- Helper: in a tree `T`, the distance between `a` and `b` equals the length of ANY simple
path `p : T.Path a b`! -/
lemma tree_edist_eq_path_length {T : SimpleGraph V} (hT : T.IsTree) {a b : V} (p : T.Path a b) :
    T.edist a b = (p.1.length : ℕ∞) := by
  apply le_antisymm
  · exact SimpleGraph.edist_le p.1
  · obtain ⟨w, hw⟩ := (hT.connected a b).exists_walk_length_eq_edist
    let w' : T.Path a b := w.toPath
    have huniq : p = w' := hT.isAcyclic.path_unique p w'
    have hlen : p.1.length ≤ w.length := by
      rw [huniq]
      exact SimpleGraph.Walk.length_bypass_le_length w
    rw [← hw]
    exact ENat.natCast_le_natCast.mpr hlen

/-- Distance from any branch vertex `x ∈ B_i` to any cycle vertex `v_k`:
`h_G(x, v_k) = a_i(x) + |i - k|`. -/
lemma edist_branch_to_cycle [Fintype V] {i k : Fin U.ℓ} {x : V} (hx : x ∈ U.branch i) :
    U.G.edist x (U.v k) = ((U.depth i x + (if i.1 ≤ k.1 then k.1 - i.1 else i.1 - k.1) : ℕ) : ℕ∞) := by
  classical
  have hrx : U.branchForest.Reachable x (U.v i) := (Finset.mem_filter.mp hx).2
  obtain ⟨px_raw⟩ := hrx
  let px : U.branchForest.Path x (U.v i) := px_raw.toPath
  let pxG : U.G.Path x (U.v i) :=
    ⟨px.1.map (SimpleGraph.Hom.ofLE U.branchForest_le),
     px.2.map (f := SimpleGraph.Hom.ofLE U.branchForest_le) Function.injective_id⟩
  have hpx_len : px.1.length = U.depth i x := by
    have hdist : U.G.edist x (U.v i) = (pxG.1.length : ℕ∞) := tree_edist_eq_path_length U.hG_tree pxG
    unfold depth
    rw [hdist, ENat.toNat_natCast]
    exact (SimpleGraph.Walk.length_map _ _).symm
  by_cases hik : i.1 ≤ k.1
  · rw [if_pos hik]
    let q : U.G.Walk (U.v i) (U.v k) := U.pathSubwalk i.1 k.1 hik k.2
    have hq_path : q.IsPath := U.pathSubwalk_isPath i.1 k.1 hik k.2
    have hdisj : ∀ w ∈ pxG.1.support, w ∈ q.support → w = U.v i := by
      intro w hwp hwq
      obtain ⟨t, ht, _, _, rfl⟩ := U.pathSubwalk_support_subset i.1 k.1 hik k.2 w hwq
      by_contra hne
      have hmem_px : U.v ⟨t, ht⟩ ∈ px.1.support := by
        simpa [pxG, SimpleGraph.Walk.support_map] using hwp
      exact U.branchForest_walk_avoids_other_cycle
        (fun h => hne (congrArg U.v h)) px.1 hmem_px
    have happ_path : (pxG.1.append q).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨pxG.2.support_nodup, hq_path.support_nodup.tail, fun a ha b hb hab => ?_⟩
      subst hab
      have ha_eq : a = U.v i := hdisj a ha (List.mem_of_mem_tail hb)
      exact not_mem_support_tail_of_isPath hq_path (ha_eq ▸ hb)
    have hdist := tree_edist_eq_path_length U.hG_tree ⟨pxG.1.append q, happ_path⟩
    rw [hdist, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_map,
      hpx_len, U.pathSubwalk_length i.1 k.1 hik k.2]
  · rw [if_neg hik]
    have hki : k.1 ≤ i.1 := by omega
    let q : U.G.Walk (U.v i) (U.v k) := (U.pathSubwalk k.1 i.1 hki i.2).reverse
    have hq_path : q.IsPath := (U.pathSubwalk_isPath k.1 i.1 hki i.2).reverse
    have hdisj : ∀ w ∈ pxG.1.support, w ∈ q.support → w = U.v i := by
      intro w hwp hwq
      have hwq' : w ∈ (U.pathSubwalk k.1 i.1 hki i.2).support := by
        simpa [q, SimpleGraph.Walk.support_reverse] using hwq
      obtain ⟨t, ht, _, _, rfl⟩ := U.pathSubwalk_support_subset k.1 i.1 hki i.2 w hwq'
      by_contra hne
      have hmem_px : U.v ⟨t, ht⟩ ∈ px.1.support := by
        simpa [pxG, SimpleGraph.Walk.support_map] using hwp
      exact U.branchForest_walk_avoids_other_cycle
        (fun h => hne (congrArg U.v h)) px.1 hmem_px
    have happ_path : (pxG.1.append q).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨pxG.2.support_nodup, hq_path.support_nodup.tail, fun a ha b hb hab => ?_⟩
      subst hab
      have ha_eq : a = U.v i := hdisj a ha (List.mem_of_mem_tail hb)
      exact not_mem_support_tail_of_isPath hq_path (ha_eq ▸ hb)
    have hdist := tree_edist_eq_path_length U.hG_tree ⟨pxG.1.append q, happ_path⟩
    rw [hdist, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_map,
      hpx_len, SimpleGraph.Walk.length_reverse, U.pathSubwalk_length k.1 i.1 hki i.2]

/-- **Theorem `thm:unicyclic_decomposition` (Distance & Reduction Formulas)** (`main.tex:1443-1493`):
For `x ∈ B_i`, `y ∈ B_j` with `0 ≤ i < j ≤ ℓ - 1`:
1. `h_G(x, y) = a_i(x) + a_j(y) + (j - i)` (`eq:unicycle_old_distance`),
2. `h_H(x, y) = a_i(x) + a_j(y) + min(j - i, ℓ - (j - i))` (`eq:unicycle_new_distance`),
3. `(x, y)` is strictly improved by restoring `e` iff `2(j - i) > ℓ`, with exact distance
   reduction `h_G(x, y) - h_H(x, y) = 2(j - i) - ℓ`.
4. Pairs in the same branch (`i = j`) are never improved (`h_H(x, y) = h_G(x, y)`). -/
theorem unicyclic_distance_decomposition
    [Fintype V] {i j : Fin U.ℓ} {x y : V} (hx : x ∈ U.branch i) (hy : y ∈ U.branch j) :
    (i.1 < j.1 →
      U.G.edist x y = ((U.depth i x + U.depth j y + (j.1 - i.1) : ℕ) : ℕ∞) ∧
      U.H.edist x y = ((U.depth i x + U.depth j y + min (j.1 - i.1) (U.ℓ - (j.1 - i.1)) : ℕ) : ℕ∞) ∧
      (U.H.edist x y < U.G.edist x y ↔ U.ℓ < 2 * (j.1 - i.1)) ∧
      (U.ℓ < 2 * (j.1 - i.1) →
        (U.G.edist x y).toNat - (U.H.edist x y).toNat = 2 * (j.1 - i.1) - U.ℓ)) ∧
    (i = j → U.H.edist x y = U.G.edist x y) := by
  classical
  have hℓ3 := U.hℓ
  have hx0 : U.G.edist x U.v0 = ((U.depth i x + i.1 : ℕ) : ℕ∞) := by
    have h := U.edist_branch_to_cycle (k := ⟨0, by omega⟩) hx
    by_cases h0 : i.1 ≤ 0
    · have hi0 : i.1 = 0 := by omega
      simp [v0, hi0] at h ⊢; exact h
    · simp only [v0, if_neg h0, Nat.sub_zero] at h ⊢; exact h
  have hxL : U.G.edist x U.vLast = ((U.depth i x + (U.ℓ - 1 - i.1) : ℕ) : ℕ∞) := by
    have h := U.edist_branch_to_cycle (k := ⟨U.ℓ - 1, by omega⟩) hx
    have hle : i.1 ≤ U.ℓ - 1 := by omega
    simp only [vLast, if_pos hle] at h ⊢; exact h
  have hy0 : U.G.edist y U.v0 = ((U.depth j y + j.1 : ℕ) : ℕ∞) := by
    have h := U.edist_branch_to_cycle (k := ⟨0, by omega⟩) hy
    by_cases h0 : j.1 ≤ 0
    · have hj0 : j.1 = 0 := by omega
      simp [v0, hj0] at h ⊢; exact h
    · simp only [v0, if_neg h0, Nat.sub_zero] at h ⊢; exact h
  have hyL : U.G.edist y U.vLast = ((U.depth j y + (U.ℓ - 1 - j.1) : ℕ) : ℕ∞) := by
    have h := U.edist_branch_to_cycle (k := ⟨U.ℓ - 1, by omega⟩) hy
    have hle : j.1 ≤ U.ℓ - 1 := by omega
    simp only [vLast, if_pos hle] at h ⊢; exact h
  constructor
  · intro hij
    have hrx : U.branchForest.Reachable x (U.v i) := (Finset.mem_filter.mp hx).2
    have hry : U.branchForest.Reachable y (U.v j) := (Finset.mem_filter.mp hy).2
    obtain ⟨px_raw⟩ := hrx
    obtain ⟨py_raw⟩ := hry
    let px : U.branchForest.Path x (U.v i) := px_raw.toPath
    let py : U.branchForest.Path y (U.v j) := py_raw.toPath
    let pxG : U.G.Path x (U.v i) :=
      ⟨px.1.map (SimpleGraph.Hom.ofLE U.branchForest_le),
       px.2.map (f := SimpleGraph.Hom.ofLE U.branchForest_le) Function.injective_id⟩
    let pyG_fwd : U.G.Path y (U.v j) :=
      ⟨py.1.map (SimpleGraph.Hom.ofLE U.branchForest_le),
       py.2.map (f := SimpleGraph.Hom.ofLE U.branchForest_le) Function.injective_id⟩
    have hpx_len : px.1.length = U.depth i x := by
      have hdist := tree_edist_eq_path_length U.hG_tree pxG
      unfold depth; rw [hdist, ENat.toNat_natCast]; exact (SimpleGraph.Walk.length_map _ _).symm
    have hpy_len : py.1.length = U.depth j y := by
      have hdist := tree_edist_eq_path_length U.hG_tree pyG_fwd
      unfold depth; rw [hdist, ENat.toNat_natCast]; exact (SimpleGraph.Walk.length_map _ _).symm
    let q : U.G.Walk (U.v i) (U.v j) := U.pathSubwalk i.1 j.1 (le_of_lt hij) j.2
    let pyG : U.G.Walk (U.v j) y := pyG_fwd.1.reverse
    have hq_path : q.IsPath := U.pathSubwalk_isPath i.1 j.1 (le_of_lt hij) j.2
    have hpyG_path : pyG.IsPath := pyG_fwd.2.reverse
    have hpq_path : (pxG.1.append q).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨pxG.2.support_nodup, hq_path.support_nodup.tail, fun a ha b hb hab => ?_⟩
      subst hab
      obtain ⟨t, ht, _, _, rfl⟩ := U.pathSubwalk_support_subset i.1 j.1 (le_of_lt hij) j.2 a (List.mem_of_mem_tail hb)
      have hmem_px : U.v ⟨t, ht⟩ ∈ px.1.support := by simpa [pxG, SimpleGraph.Walk.support_map] using ha
      have heq_ti : (⟨t, ht⟩ : Fin U.ℓ) = i := by
        by_contra hne; exact U.branchForest_walk_avoids_other_cycle hne px.1 hmem_px
      rw [heq_ti] at hb
      exact not_mem_support_tail_of_isPath hq_path hb
    have hfull_path : ((pxG.1.append q).append pyG).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨hpq_path.support_nodup, hpyG_path.support_nodup.tail, fun a ha b hb hab => ?_⟩
      subst hab
      have hb_in_py : a ∈ py.1.support := by
        have h1 : a ∈ pyG.support := List.mem_of_mem_tail hb
        simpa [pyG, pyG_fwd, SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_map] using h1
      have ha_reach_j : U.branchForest.Reachable a (U.v j) :=
        SimpleGraph.Walk.reachable (py.1.dropUntil a hb_in_py)
      rw [SimpleGraph.Walk.support_append, List.mem_append] at ha
      rcases ha with ha_px | ha_q
      · have ha_in_px : a ∈ px.1.support := by simpa [pxG, SimpleGraph.Walk.support_map] using ha_px
        have ha_reach_i : U.branchForest.Reachable a (U.v i) :=
          SimpleGraph.Walk.reachable (px.1.dropUntil a ha_in_px)
        exact U.not_branchForest_reachable_cycle (Fin.ne_of_lt hij) (ha_reach_i.symm.trans ha_reach_j)
      · obtain ⟨t, ht, _, _, rfl⟩ := U.pathSubwalk_support_subset i.1 j.1 (le_of_lt hij) j.2 a (List.mem_of_mem_tail ha_q)
        have heq_tj : (⟨t, ht⟩ : Fin U.ℓ) = j := by
          by_contra hne; exact U.branchForest_walk_avoids_other_cycle hne py.1 hb_in_py
        rw [heq_tj] at hb
        exact not_mem_support_tail_of_isPath hpyG_path hb
    have hG_dist : U.G.edist x y = ((U.depth i x + U.depth j y + (j.1 - i.1) : ℕ) : ℕ∞) := by
      have hdist := tree_edist_eq_path_length U.hG_tree ⟨(pxG.1.append q).append pyG, hfull_path⟩
      rw [hdist, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_map,
        hpx_len, hpy_len, U.pathSubwalk_length i.1 j.1 (le_of_lt hij) j.2]
      exact congrArg Nat.cast (by omega)
    have hH_dist : U.H.edist x y =
        ((U.depth i x + U.depth j y + min (j.1 - i.1) (U.ℓ - (j.1 - i.1)) : ℕ) : ℕ∞) := by
      unfold H
      rw [single_edge_edist_update U.G U.v0_ne_vLast x y,
          SimpleGraph.edist_comm (u := U.vLast) (v := y),
          SimpleGraph.edist_comm (u := U.v0) (v := y),
          hG_dist, hx0, hyL, hxL, hy0]
      have h1 : ((U.depth i x + i.1 : ℕ) : ℕ∞) + 1 + ((U.depth j y + (U.ℓ - 1 - j.1) : ℕ) : ℕ∞)
          = ((U.depth i x + U.depth j y + (U.ℓ - (j.1 - i.1)) : ℕ) : ℕ∞) := by
        have hnat : (U.depth i x + i.1) + 1 + (U.depth j y + (U.ℓ - 1 - j.1))
            = U.depth i x + U.depth j y + (U.ℓ - (j.1 - i.1)) := by omega
        exact_mod_cast hnat
      have h2 : ((U.depth i x + (U.ℓ - 1 - i.1) : ℕ) : ℕ∞) + 1 + ((U.depth j y + j.1 : ℕ) : ℕ∞)
          = ((U.depth i x + U.depth j y + (U.ℓ + j.1 - i.1) : ℕ) : ℕ∞) := by
        have hnat : (U.depth i x + (U.ℓ - 1 - i.1)) + 1 + (U.depth j y + j.1)
            = U.depth i x + U.depth j y + (U.ℓ + j.1 - i.1) := by omega
        exact_mod_cast hnat
      rw [h1, h2]
      have hnat_min :
          min (U.depth i x + U.depth j y + (j.1 - i.1))
            (min (U.depth i x + U.depth j y + (U.ℓ - (j.1 - i.1)))
                 (U.depth i x + U.depth j y + (U.ℓ + j.1 - i.1)))
          = U.depth i x + U.depth j y + min (j.1 - i.1) (U.ℓ - (j.1 - i.1)) := by omega
      have henat_min : ∀ a b : ℕ, ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) (b : ℕ∞) := fun a b => by
        rcases le_total a b with h | h
        · rw [min_eq_left h, min_eq_left (ENat.natCast_le_natCast.mpr h)]
        · rw [min_eq_right h, min_eq_right (ENat.natCast_le_natCast.mpr h)]
      rw [← henat_min, ← henat_min, hnat_min]
    refine ⟨hG_dist, hH_dist, ?_, ?_⟩
    · rw [hG_dist, hH_dist, ENat.natCast_lt_natCast]; omega
    · intro h2k
      rw [hG_dist, hH_dist, ENat.toNat_natCast, ENat.toNat_natCast]; omega
  · rintro rfl
    unfold H
    rw [single_edge_edist_update U.G U.v0_ne_vLast x y,
        SimpleGraph.edist_comm (u := U.vLast) (v := y),
        SimpleGraph.edist_comm (u := U.v0) (v := y),
        hx0, hyL, hxL, hy0]
    have htri : U.G.edist x y ≤ ((U.depth i x + U.depth i y : ℕ) : ℕ∞) := by
      calc U.G.edist x y ≤ U.G.edist x (U.v i) + U.G.edist (U.v i) y := SimpleGraph.edist_triangle
        _ = U.G.edist x (U.v i) + U.G.edist y (U.v i) := by
              rw [SimpleGraph.edist_comm (u := U.v i) (v := y)]
        _ = ((U.depth i x : ℕ) : ℕ∞) + ((U.depth i y : ℕ) : ℕ∞) := by
              have hfx : U.G.edist x (U.v i) ≠ ⊤ :=
                SimpleGraph.edist_ne_top_iff_reachable.mpr (U.hG_tree.connected _ _)
              have hfy : U.G.edist y (U.v i) ≠ ⊤ :=
                SimpleGraph.edist_ne_top_iff_reachable.mpr (U.hG_tree.connected _ _)
              unfold depth; rw [ENat.coe_toNat hfx, ENat.coe_toNat hfy]
        _ = ((U.depth i x + U.depth i y : ℕ) : ℕ∞) := by push_cast; rfl
    have hge1 : ((U.depth i x + U.depth i y : ℕ) : ℕ∞)
        ≤ ((U.depth i x + i.1 : ℕ) : ℕ∞) + 1 + ((U.depth i y + (U.ℓ - 1 - i.1) : ℕ) : ℕ∞) := by
      have hcast : ((U.depth i x + i.1 : ℕ) : ℕ∞) + 1 + ((U.depth i y + (U.ℓ - 1 - i.1) : ℕ) : ℕ∞)
          = (((U.depth i x + i.1) + 1 + (U.depth i y + (U.ℓ - 1 - i.1)) : ℕ) : ℕ∞) := by
        push_cast; rfl
      rw [hcast]
      exact ENat.natCast_le_natCast.mpr (by omega)
    have hge2 : ((U.depth i x + U.depth i y : ℕ) : ℕ∞)
        ≤ ((U.depth i x + (U.ℓ - 1 - i.1) : ℕ) : ℕ∞) + 1 + ((U.depth i y + i.1 : ℕ) : ℕ∞) := by
      have hcast : ((U.depth i x + (U.ℓ - 1 - i.1) : ℕ) : ℕ∞) + 1 + ((U.depth i y + i.1 : ℕ) : ℕ∞)
          = (((U.depth i x + (U.ℓ - 1 - i.1)) + 1 + (U.depth i y + i.1) : ℕ) : ℕ∞) := by
        push_cast; rfl
      rw [hcast]
      exact ENat.natCast_le_natCast.mpr (by omega)
    exact min_eq_left (le_min (le_trans htri hge1) (le_trans htri hge2))

end UnicyclicSetup

/-! ### Corollary `cor:unicycle_linear_mass` (`main.tex:1505-1534`) -/

/-- **Corollary `cor:unicycle_linear_mass`** (`main.tex:1505-1534`):
For any cycle length `ℓ ≥ 3`, branch masses `b : ℕ → ℝ`, and normalizing constant `Z`,
with `q_ℓ = ℓ / 2 + 1` and suffix sums `S_0(t) = ∑_{j=t}^{ℓ-1} b_j`, `S_1(t) = ∑_{j=t}^{ℓ-1} j b_j`:
1. `∑_{0 ≤ i < j < ℓ, 2(j-i) > ℓ} (b_i b_j / Z) = (1 / Z) ∑_{i=0}^{ℓ-1-q_ℓ} b_i S_0(i + q_ℓ)`.
2. `∑_{0 ≤ i < j < ℓ, 2(j-i) > ℓ} (2(j-i) - ℓ) (b_i b_j / Z) = (1 / Z) ∑_{i=0}^{ℓ-1-q_ℓ} b_i (2 S_1(i + q_ℓ) - (2i + ℓ) S_0(i + q_ℓ))`. -/
theorem unicycle_linear_mass_suffix
    {ℓ : ℕ} (_hℓ : 3 ≤ ℓ) (b : ℕ → ℝ) (Z : ℝ) :
    let qℓ := ℓ / 2 + 1
    let S0 : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ico t ℓ, b j
    let S1 : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ico t ℓ, (j : ℝ) * b j
    let pairs := ((Finset.range ℓ) ×ˢ (Finset.range ℓ)).filter
      fun p => p.1 < p.2 ∧ ℓ < 2 * (p.2 - p.1)
    (∑ p ∈ pairs, b p.1 * b p.2 / Z =
      (1 / Z) * ∑ i ∈ Finset.range (ℓ - qℓ), b i * S0 (i + qℓ)) ∧
    (∑ p ∈ pairs, ((2 * (p.2 - p.1) - ℓ : ℕ) : ℝ) * (b p.1 * b p.2 / Z) =
      (1 / Z) * ∑ i ∈ Finset.range (ℓ - qℓ),
        b i * (2 * S1 (i + qℓ) - (2 * (i : ℝ) + (ℓ : ℝ)) * S0 (i + qℓ))) := by
  dsimp only
  set qℓ := ℓ / 2 + 1
  set S0 : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ico t ℓ, b j
  set S1 : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ico t ℓ, (j : ℝ) * b j
  set pairs := ((Finset.range ℓ) ×ˢ (Finset.range ℓ)).filter
    fun p => p.1 < p.2 ∧ ℓ < 2 * (p.2 - p.1)
  have hcond : ∀ i j : ℕ, i < ℓ → j < ℓ →
      ((i < j ∧ ℓ < 2 * (j - i)) ↔ (i < ℓ - qℓ ∧ i + qℓ ≤ j)) := by
    intro i j _ _
    simp only [qℓ]; omega
  have hsum_pairs : ∀ f : ℕ → ℕ → ℝ,
      ∑ p ∈ pairs, f p.1 p.2 = ∑ i ∈ Finset.range (ℓ - qℓ), ∑ j ∈ Finset.Ico (i + qℓ) ℓ, f i j := by
    intro f
    rw [Finset.sum_filter, Finset.sum_product]
    have hsub : Finset.range (ℓ - qℓ) ⊆ Finset.range ℓ :=
      Finset.range_mono (Nat.sub_le _ _)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < ℓ := Finset.mem_range.mp (hsub hi)
      have hi_q : i < ℓ - qℓ := Finset.mem_range.mp hi
      have hIco_sub : Finset.Ico (i + qℓ) ℓ ⊆ Finset.range ℓ := fun j hj =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      rw [← Finset.sum_subset hIco_sub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < ℓ := (Finset.mem_Ico.mp hj).2
        have hj_ge : i + qℓ ≤ j := (Finset.mem_Ico.mp hj).1
        rw [if_pos ((hcond i j hi_lt hj_lt).mpr ⟨hi_q, hj_ge⟩)]
      · intro j hj hnot
        have hj_lt : j < ℓ := Finset.mem_range.mp hj
        have hnot_ge : ¬ (i + qℓ ≤ j) := fun hge => hnot (Finset.mem_Ico.mpr ⟨hge, hj_lt⟩)
        have hfalse : ¬ (i < j ∧ ℓ < 2 * (j - i)) := fun h =>
          hnot_ge ((hcond i j hi_lt hj_lt).mp h).2
        rw [if_neg hfalse]
    · intro i hi hnot
      refine Finset.sum_eq_zero fun j hj => ?_
      have hi_lt : i < ℓ := Finset.mem_range.mp hi
      have hj_lt : j < ℓ := Finset.mem_range.mp hj
      have hnot_q : ¬ (i < ℓ - qℓ) := fun h => hnot (Finset.mem_range.mpr h)
      have hfalse : ¬ (i < j ∧ ℓ < 2 * (j - i)) := fun h =>
        hnot_q ((hcond i j hi_lt hj_lt).mp h).1
      rw [if_neg hfalse]
  constructor
  · rw [hsum_pairs (fun i j => b i * b j / Z), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [S0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [hsum_pairs (fun i j => ((2 * (j - i) - ℓ : ℕ) : ℝ) * (b i * b j / Z)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [S0, S1, Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_ge : i + qℓ ≤ j := (Finset.mem_Ico.mp hj).1
    have hlt_ij : i < j := by simp only [qℓ] at hj_ge; omega
    have h2_gt : ℓ ≤ 2 * (j - i) := by simp only [qℓ] at hj_ge; omega
    have hcast : ((2 * (j - i) - ℓ : ℕ) : ℝ) = 2 * (j : ℝ) - (2 * (i : ℝ) + (ℓ : ℝ)) := by
      rw [Nat.cast_sub h2_gt, Nat.cast_mul, Nat.cast_sub (le_of_lt hlt_ij)]
      push_cast; ring
    rw [hcast]; ring

/-! ### Corollary `cor:unicycle_depth_convolution` (`main.tex:1589-1618`) -/

/-- **Corollary `cor:unicycle_depth_convolution`** (`main.tex:1589-1618`):
Under a product-form prior with branch partition `B : ℕ → Finset V`, branch depths `a : V → ℕ`,
and vertex masses `μ : V → ℝ`, the depth-histogram convolution formula `eq:unicycle_overlap_convolution`
equals the exact unicyclic overlap profile `eq:unicycle_overlap` for every integer radius `r : ℕ`. -/
theorem unicycle_depth_convolution_identity
    [Fintype V] {ℓ : ℕ} (_hℓ : 3 ≤ ℓ)
    (B : ℕ → Finset V) (a : V → ℕ) (μ : V → ℝ) (Z : ℝ) (r : ℕ) :
    let qℓ := ℓ / 2 + 1
    let hist : ℕ → ℕ → ℝ := fun i t => ∑ x ∈ (B i).filter (fun x => a x = t), μ x
    let C : ℕ → ℕ → ℝ := fun k z =>
      ∑ i ∈ Finset.range (ℓ - k), ∑ t ∈ Finset.range (z + 1), hist i t * hist (i + k) (z - t)
    (∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.Ico (i + qℓ) ℓ,
      ∑ x ∈ B i, ∑ y ∈ B j,
        if a x + a y + ℓ - (j - i) ≤ r ∧ r < a x + a y + (j - i) then μ x * μ y / Z else 0)
    = (1 / Z) * ∑ k ∈ Finset.Ico qℓ ℓ,
        ∑ z ∈ Finset.Icc ((r : ℤ) - (k : ℤ) + 1) ((r : ℤ) - (ℓ : ℤ) + (k : ℤ)),
          if 0 ≤ z then C k z.toNat else 0 := by
  dsimp only
  set qℓ := ℓ / 2 + 1
  set hist : ℕ → ℕ → ℝ := fun i t => ∑ x ∈ (B i).filter (fun x => a x = t), μ x
  set C : ℕ → ℕ → ℝ := fun k z =>
    ∑ i ∈ Finset.range (ℓ - k), ∑ t ∈ Finset.range (z + 1), hist i t * hist (i + k) (z - t)
  have hconv_ik : ∀ (k : ℕ) (_hk_q : qℓ ≤ k) (hk_lt : k < ℓ) (i : ℕ) (_hi : i < ℓ - k),
      (∑ x ∈ B i, ∑ y ∈ B (i + k),
        if a x + a y + ℓ - k ≤ r ∧ r < a x + a y + k then μ x * μ y else 0)
      = ∑ z ∈ Finset.Icc ((r : ℤ) - (k : ℤ) + 1) ((r : ℤ) - (ℓ : ℤ) + (k : ℤ)),
          if 0 ≤ z then ∑ t ∈ Finset.range (z.toNat + 1), hist i t * hist (i + k) (z.toNat - t) else 0 := by
    intro k _hk_q hk_lt i _
    have hfiber_z : ∀ z : ℕ,
        ∑ t ∈ Finset.range (z + 1), hist i t * hist (i + k) (z - t)
        = ∑ x ∈ B i, ∑ y ∈ B (i + k), if a x + a y = z then μ x * μ y else 0 := by
      intro z
      have hexp : ∀ t : ℕ, hist i t * hist (i + k) (z - t)
          = ∑ x ∈ B i, ∑ y ∈ B (i + k), if a x = t ∧ a y = z - t then μ x * μ y else 0 := by
        intro t
        simp only [hist, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : a x = t <;> by_cases h2 : a y = z - t <;> simp [h1, h2]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hsum : a x + a y = z
      · rw [if_pos hsum]
        rw [Finset.sum_eq_single (a x)]
        · have hsub : z - a x = a y := by omega
          simp [hsub]
        · intro t _ hne; simp [hne.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · rw [if_neg hsum]
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht_le : t ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        by_cases htx : a x = t
        · have hty : a y ≠ z - t := by omega
          simp [htx, hty]
        · simp [htx]
    have hrhs : ∑ z ∈ Finset.Icc ((r : ℤ) - (k : ℤ) + 1) ((r : ℤ) - (ℓ : ℤ) + (k : ℤ)),
          (if 0 ≤ z then ∑ t ∈ Finset.range (z.toNat + 1), hist i t * hist (i + k) (z.toNat - t) else 0)
        = ∑ x ∈ B i, ∑ y ∈ B (i + k),
            ∑ z ∈ Finset.Icc ((r : ℤ) - (k : ℤ) + 1) ((r : ℤ) - (ℓ : ℤ) + (k : ℤ)),
              if 0 ≤ z ∧ a x + a y = z.toNat then μ x * μ y else 0 := by
      have h1 : ∀ z : ℤ,
          (if 0 ≤ z then ∑ t ∈ Finset.range (z.toNat + 1), hist i t * hist (i + k) (z.toNat - t) else 0)
          = ∑ x ∈ B i, ∑ y ∈ B (i + k), if 0 ≤ z ∧ a x + a y = z.toNat then μ x * μ y else 0 := by
        intro z
        by_cases hz : 0 ≤ z
        · rw [if_pos hz, hfiber_z z.toNat]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp [hz]
        · rw [if_neg hz]
          symm; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hz]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    rw [hrhs]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    set s : ℕ := a x + a y
    have hiff_z : (s + ℓ - k ≤ r ∧ r < s + k) ↔
        ((s : ℤ) ∈ Finset.Icc ((r : ℤ) - (k : ℤ) + 1) ((r : ℤ) - (ℓ : ℤ) + (k : ℤ))) := by
      rw [Finset.mem_Icc]
      have hk_le : k ≤ ℓ := le_of_lt hk_lt
      omega
    by_cases hcond : s + ℓ - k ≤ r ∧ r < s + k
    · rw [if_pos hcond]
      have hmem : (s : ℤ) ∈ Finset.Icc ((r : ℤ) - (k : ℤ) + 1) ((r : ℤ) - (ℓ : ℤ) + (k : ℤ)) :=
        hiff_z.mp hcond
      symm
      rw [Finset.sum_eq_single (s : ℤ)]
      · simp
      · intro z _ hne
        have hnot : ¬ (0 ≤ z ∧ s = z.toNat) := by
          rintro ⟨hz0, hs⟩; exact hne (by omega)
        simp [hnot]
      · intro hnot; exact (hnot hmem).elim
    · rw [if_neg hcond]
      symm
      refine Finset.sum_eq_zero fun z hz => ?_
      have hnot : ¬ (0 ≤ z ∧ s = z.toNat) := by
        rintro ⟨hz0, hs⟩
        have hzeq : z = (s : ℤ) := by omega
        exact hcond (hiff_z.mpr (hzeq ▸ hz))
      simp [hnot]
  have hreindex :
      (∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.Ico (i + qℓ) ℓ,
        ∑ x ∈ B i, ∑ y ∈ B j,
          if a x + a y + ℓ - (j - i) ≤ r ∧ r < a x + a y + (j - i) then μ x * μ y / Z else 0)
      = (1 / Z) * ∑ k ∈ Finset.Ico qℓ ℓ, ∑ i ∈ Finset.range (ℓ - k),
          ∑ x ∈ B i, ∑ y ∈ B (i + k),
            if a x + a y + ℓ - k ≤ r ∧ r < a x + a y + k then μ x * μ y else 0 := by
    have hlhs_div :
        (∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.Ico (i + qℓ) ℓ,
          ∑ x ∈ B i, ∑ y ∈ B j,
            if a x + a y + ℓ - (j - i) ≤ r ∧ r < a x + a y + (j - i) then μ x * μ y / Z else 0)
        = (1 / Z) * ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.Ico (i + qℓ) ℓ,
            ∑ x ∈ B i, ∑ y ∈ B j,
              if a x + a y + ℓ - (j - i) ≤ r ∧ r < a x + a y + (j - i) then μ x * μ y else 0 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [hlhs_div]
    congr 1
    let F : ℕ → ℕ → ℝ := fun i j =>
      ∑ x ∈ B i, ∑ y ∈ B j,
        if a x + a y + ℓ - (j - i) ≤ r ∧ r < a x + a y + (j - i) then μ x * μ y else 0
    have hFik : (∑ k ∈ Finset.Ico qℓ ℓ, ∑ i ∈ Finset.range (ℓ - k),
          ∑ x ∈ B i, ∑ y ∈ B (i + k),
            if a x + a y + ℓ - k ≤ r ∧ r < a x + a y + k then μ x * μ y else 0)
        = ∑ k ∈ Finset.Ico qℓ ℓ, ∑ i ∈ Finset.range (ℓ - k), F i (i + k) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      simp [F]
    rw [hFik]
    change ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.Ico (i + qℓ) ℓ, F i j = _
    rw [Finset.sum_sigma' (Finset.range ℓ) (fun i => Finset.Ico (i + qℓ) ℓ) F,
        Finset.sum_sigma' (Finset.Ico qℓ ℓ) (fun k => Finset.range (ℓ - k)) (fun k i => F i (i + k))]
    refine Finset.sum_bij (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
      omega
    · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨hk, hi⟩
      have hi' : i₁ = i₂ := by simpa using hi
      subst hi'
      have hj' : j₁ = j₂ := by omega
      subst hj'; rfl
    · intro ⟨k, i⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
      refine ⟨⟨i, i + k⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]; omega
      · simp
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
      have : i + (j - i) = j := by omega
      simp [this]
  rw [hreindex]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases Finset.mem_Ico.mp hk with ⟨hk_q, hk_lt⟩
  have hsum_i : ∑ i ∈ Finset.range (ℓ - k),
        ∑ x ∈ B i, ∑ y ∈ B (i + k),
          (if a x + a y + ℓ - k ≤ r ∧ r < a x + a y + k then μ x * μ y else 0)
      = ∑ i ∈ Finset.range (ℓ - k),
          ∑ z ∈ Finset.Icc ((r : ℤ) - (k : ℤ) + 1) ((r : ℤ) - (ℓ : ℤ) + (k : ℤ)),
            if 0 ≤ z then ∑ t ∈ Finset.range (z.toNat + 1), hist i t * hist (i + k) (z.toNat - t) else 0 :=
    Finset.sum_congr rfl fun i hi => hconv_ik k hk_q hk_lt i (Finset.mem_range.mp hi)
  rw [hsum_i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : 0 ≤ z
  · simp [hz]; rfl
  · simp [hz]

/-! ### Proposition `prop:unicycle_edge_dichotomy` (`main.tex:1622-1660`) -/

/-- **Proposition `prop:unicycle_edge_dichotomy`** (`main.tex:1635-1660`):
Let `H` be a connected graph and `e = {u, v}` an edge of `H` (`H.Adj u v`), with `G = H - e`.
1. (Bridge case) If `G.edist u v = ⊤`, then restoring `e` is a pure reconnection action:
   `Γ_∞(G, e) = Π_π(A, B)` where `A = {x : G.Reachable x u}` and `B = {y : G.Reachable y v}`.
2. (Cycle-edge case) If `G.edist u v < ⊤`, then restoring `e` is a pure shortcut action and
   the redundancy recoverability value satisfies:
   `RV_∞(H, e) = D_∞(G) = Γ_∞(G, e) = max_{r ∈ ℕ} Φ_{G,e}(r)`. -/
theorem unicycle_bridge_cycle_dichotomy
    [Fintype V] {H : SimpleGraph V} (hH_conn : H.Connected) {u v : V} (hH_adj : H.Adj u v) :
    letI := Classical.decRel (H.deleteEdges {s(u, v)}).Reachable
    let G := H.deleteEdges {s(u, v)}
    let A : Finset V := Finset.univ.filter fun x => G.Reachable x u
    let B : Finset V := Finset.univ.filter fun y => G.Reachable y v
    let RV_inf := sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G H W.w))
    (G.edist u v = ⊤ →
      Disjoint A B ∧
      P.finiteImproved G H = ∅ ∧
      RV_inf = P.crossMass A B) ∧
    (G.edist u v < ⊤ →
      P.newlyConnected G H = ∅ ∧
      RV_inf = P.univDeficit H G ∧
      RV_inf = (Finset.range (Fintype.card V + 1)).sup' (by simp)
        (fun r : ℕ => P.shortcutOverlap G u v r)) := by
  classical
  intro G A B RV_inf
  have hGe_eq : addEdge G u v = H := by
    ext a b
    simp only [addEdge, G, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro (⟨h1, _⟩ | ⟨heq, _⟩)
      · exact h1
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hH_adj
        · exact hH_adj.symm
    · intro hab
      by_cases hpair : s(a, b) = s(u, v)
      · exact Or.inr ⟨hpair, hab.ne⟩
      · exact Or.inl ⟨hab, hpair⟩
  have hGH : G ≤ H := SimpleGraph.deleteEdges_le _
  constructor
  · intro hinf
    have hnot_uv : ¬ G.Reachable u v := fun hr =>
      (SimpleGraph.edist_ne_top_iff_reachable.mpr hr) hinf
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxa hxb
      exact hnot_uv ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)
    have hF_empty : P.finiteImproved G H = ∅ := by
      rw [← hGe_eq]
      exact (P.single_edge_gain_dichotomy G hH_adj.ne (fun _ => 0)).1 hinf |>.1
    have hnewly_eq : P.newlyConnected G H = P.Ω.filter (crossesSets A B) := by
      ext k; simp only [newlyConnected, Finset.mem_filter]
      constructor
      · rintro ⟨hk, htopG, hfinH⟩
        refine ⟨hk, ?_⟩
        induction k using Sym2.ind with
        | _ x y =>
          simp only [pairDist_mk, crossesSets_mk, A, B, Finset.mem_filter, Finset.mem_univ, true_and] at htopG hfinH ⊢
          rw [← hGe_eq, single_edge_edist_update G hH_adj.ne x y, htopG, min_eq_right le_top] at hfinH
          rcases min_lt_iff.mp hfinH with h1 | h2
          · exact Or.inl ⟨SimpleGraph.edist_ne_top_iff_reachable.mp (fun ht => by simp [ht] at h1),
              (SimpleGraph.edist_ne_top_iff_reachable.mp (fun ht => by simp [ht] at h1)).symm⟩
          · exact Or.inr ⟨SimpleGraph.edist_ne_top_iff_reachable.mp (fun ht => by simp [ht] at h2),
              (SimpleGraph.edist_ne_top_iff_reachable.mp (fun ht => by simp [ht] at h2)).symm⟩
      · rintro ⟨hk, hcr⟩
        refine ⟨hk, ?_⟩
        induction k using Sym2.ind with
        | _ x y =>
          simp only [pairDist_mk, crossesSets_mk, A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hcr ⊢
          refine ⟨?_, lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr (hH_conn x y))⟩
          apply SimpleGraph.edist_eq_top_of_not_reachable
          intro hxy
          rcases hcr with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
          · exact hnot_uv (hxu.symm.trans (hxy.trans hyv))
          · exact hnot_uv (hyu.symm.trans (hxy.symm.trans hxv))
    have hRV : RV_inf = P.crossMass A B := by
      change sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G H W.w)) = P.crossMass A B
      rw [P.worst_profile_action_gain hGH]
      have hdiff_eq : ∀ r : ℝ, P.tail G r - P.tail H r =
          ∑ k ∈ P.newlyConnected G H, if ¬ ltENat r (pairDist H k) then P.π k else 0 := by
        intro r
        unfold tail newlyConnected
        rw [← Finset.sum_sub_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hd_le : pairDist H k ≤ pairDist G k := by
          induction k using Sym2.ind with | _ x y => exact edist_anti_graph hGH x y
        by_cases htopG : pairDist G k = ⊤
        · have hfinH : pairDist H k < ⊤ := by
            induction k using Sym2.ind with
            | _ x y => exact lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr (hH_conn x y))
          simp only [htopG, hfinH, and_self, ↓reduceIte, ltENat_top]
          by_cases hlt : ltENat r (pairDist H k) <;> simp [hlt]
        · have hfinG : pairDist G k < ⊤ := lt_top_iff_ne_top.mpr htopG
          have heq : pairDist H k = pairDist G k := by
            by_contra hne
            have hlt : pairDist H k < pairDist G k := lt_of_le_of_ne hd_le hne
            have hmem : k ∈ P.finiteImproved G H := Finset.mem_filter.mpr ⟨hk, hlt, hfinG⟩
            rw [hF_empty] at hmem
            exact Finset.notMem_empty k hmem
          by_cases hlt : ltENat r (pairDist G k) <;> simp [htopG, heq, hlt]
      apply le_antisymm
      · apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨r, rfl⟩
        dsimp only; rw [hdiff_eq r]
        unfold crossMass; rw [← hnewly_eq]
        refine Finset.sum_le_sum fun k hk => ?_
        split_ifs <;> linarith [P.π_nonneg (Finset.mem_filter.mp hk).1]
      · let R : ℝ := ((Fintype.card V : ℕ) : ℝ)
        have hle_R : P.crossMass A B ≤ P.tail G R - P.tail H R := by
          rw [hdiff_eq R]; unfold crossMass; rw [← hnewly_eq]
          refine Finset.sum_le_sum fun k _ => ?_
          have hnot_lt : ¬ ltENat R (pairDist H k) := by
            induction k using Sym2.ind with
            | _ x y =>
              simp only [pairDist_mk]
              have hfin : H.edist x y < ⊤ :=
                lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr (hH_conn x y))
              obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
              have hd_nat : d ≤ Fintype.card V - 1 :=
                ENat.natCast_le_natCast.mp (by rw [hd]; exact edist_le_card_sub_one H (hH_conn x y))
              rw [← hd, ltENat_nat]
              have hle_r : (d : ℝ) ≤ (Fintype.card V : ℝ) := by
                exact_mod_cast Nat.le_trans hd_nat (Nat.sub_le _ _)
              show ¬ ((Fintype.card V : ℝ) < (d : ℝ))
              linarith
          simp [hnot_lt]
        exact le_trans hle_R (le_csSup P.tail_diff_bddAbove ⟨R, rfl⟩)
    exact ⟨hdisj, hF_empty, hRV⟩
  · intro hfin_uv
    have hC_empty : P.newlyConnected G H = ∅ := by
      rw [← hGe_eq]
      exact (P.single_edge_gain_dichotomy G hH_adj.ne (fun _ => 0)).2 hfin_uv |>.1
    have hD_eq : RV_inf = P.univDeficit H G := by
      change sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G H W.w)) = P.univDeficit H G
      rw [P.worst_profile_deficit_identity hGH]
      rfl
    have hmax_eq : RV_inf = (Finset.range (Fintype.card V + 1)).sup' (by simp)
        (fun r : ℕ => P.shortcutOverlap G u v r) := by
      change sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G H W.w)) = _
      rw [← hGe_eq]
      exact (P.exact_universal_shortcut_gain G hH_adj.ne hfin_uv).1
    exact ⟨hC_empty, hD_eq, hmax_eq⟩

end DemandPrior

end SelfHealing
