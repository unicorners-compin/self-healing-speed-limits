import SelfHealingSpeedLimits.PowerBounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Exact Speed Limits for Tree Restoration

Formalizes Section 8 (`sec:trees`) of `main.tex`:
- **Theorem `thm:tree_influence`**: Exact pair influence in a failed tree `G ≤ T`,
  exact tail deficit `δ_G(r)`, universal deficit `D_∞(G) = ∑_{a<b} Π_π(C_a, C_b)`,
  exact universal gain `Γ_∞(G, e) = D_∞(G) - D_∞(G + e) = Π_π(C_a, C_b)`, and power `V_∞`.
- **Corollary `cor:tree_product_mass`**: Closed forms of `Π_π(A, B)` under product-form
  and uniform all-pairs demand priors.
- **Theorem `thm:tree_tight`**: Tight complete-failure speed limit on every tree:
  1. Cumulative lower bound `D_∞(G_q) ≥ 1 - C(q + 1, 2) / C(n, 2)` for every `q`-edge forest `G_q ≤ T`.
  2. Exact attainment on EVERY tree `T` via a `(q + 1)`-vertex connected subtree.
  3. Exact closed-form optimal step count `N_∞^*(ε) = ⌈(√(1 + 4(1 - ε)n(n - 1)) - 1) / 2⌉`.
-/

namespace SelfHealing

open Finset BigOperators SimpleGraph

namespace DemandPrior

variable {V : Type*} [DecidableEq V] (P : DemandPrior V)

/-! ### Cross-component pair mass `Π_π(A, B)` (`eq:cross_mass`) -/

/-- Boolean decision for whether an unordered pair `k = {x, y}` crosses between `A` and `B`. -/
def crossesSetsBool (A B : Finset V) (k : Sym2 V) : Bool :=
  Sym2.lift ⟨fun x y => (x ∈ A && y ∈ B) || (x ∈ B && y ∈ A),
    fun x y => by simp [Bool.and_comm, Bool.or_comm]⟩ k

/-- Predicate that an unordered pair `k = {x, y}` crosses between sets `A` and `B`. -/
def crossesSets (A B : Finset V) (k : Sym2 V) : Prop :=
  crossesSetsBool A B k = true

instance (A B : Finset V) (k : Sym2 V) : Decidable (crossesSets A B k) :=
  inferInstanceAs (Decidable (crossesSetsBool A B k = true))

@[simp] lemma crossesSets_mk (A B : Finset V) (x y : V) :
    crossesSets A B s(x, y) ↔ (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) := by
  simp [crossesSets, crossesSetsBool]

/-- Declared pair mass `Π_π(A, B)` between disjoint vertex sets `A, B ⊆ V` (`eq:cross_mass`). -/
noncomputable def crossMass (A B : Finset V) : ℝ :=
  ∑ k ∈ P.Ω.filter (crossesSets A B), P.π k

/-- Total pair mass separated across distinct connected components of `G`. -/
noncomputable def separatedMass (G : SimpleGraph V) : ℝ :=
  ∑ k ∈ P.Ω.filter (fun k => pairDist G k = ⊤), P.π k

/-! ### Theorem `thm:tree_influence` (`main.tex:1310-1354`) -/

/-- Fundamental tree-subgraph distance lemma: if `T` is a tree and `G ≤ T`, then any pair
reachable in `G` has the exact same extended distance in `G` as in `T`. -/
lemma edist_eq_of_reachable_sub_tree
    {T G : SimpleGraph V} (hT : T.IsTree) (hGT : G ≤ T) {x y : V} (hr : G.Reachable x y) :
    G.edist x y = T.edist x y := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    let p' : G.Path x y := p.toPath
    have hp'_len : p'.1.length ≤ p.length := SimpleGraph.Walk.length_bypass_le_length p
    let pT : T.Path x y := ⟨p'.1.map (SimpleGraph.Hom.ofLE hGT),
      p'.2.map (f := SimpleGraph.Hom.ofLE hGT) Function.injective_id⟩
    obtain ⟨q, hq⟩ := (hT.connected x y).exists_walk_length_eq_edist
    let q' : T.Path x y := q.toPath
    have hq'_len : q'.1.length ≤ q.length := SimpleGraph.Walk.length_bypass_le_length q
    have huniq : pT = q' := hT.isAcyclic.path_unique pT q'
    have hlen_eq : p'.1.length = q'.1.length := by
      calc p'.1.length = pT.1.length := (SimpleGraph.Walk.length_map _ _).symm
        _ = q'.1.length := congrArg (fun r => r.1.length) huniq
    calc G.edist x y ≤ (p'.1.length : ℕ∞) := SimpleGraph.edist_le p'.1
      _ = (q'.1.length : ℕ∞) := by rw [hlen_eq]
      _ ≤ (q.length : ℕ∞) := ENat.natCast_le_natCast.mpr hq'_len
      _ = T.edist x y := hq
  · exact SimpleGraph.edist_anti hGT

/-- In a tree `T`, deleting an edge `e = {u, v}` (i.e. any subgraph `G ≤ T` not containing `e`)
leaves `u` and `v` in different connected components. -/
lemma not_reachable_of_missing_tree_edge
    {T G : SimpleGraph V} (hT : T.IsTree) (hGT : G ≤ T) {u v : V}
    (hT_adj : T.Adj u v) (hG_not : ¬ G.Adj u v) :
    ¬ G.Reachable u v := by
  intro hr
  obtain ⟨p⟩ := hr
  let p' : G.Path u v := p.toPath
  let pT : T.Path u v := ⟨p'.1.map (SimpleGraph.Hom.ofLE hGT),
    p'.2.map (f := SimpleGraph.Hom.ofLE hGT) Function.injective_id⟩
  let eWalk : T.Walk u v := SimpleGraph.Walk.cons hT_adj .nil
  let ePath : T.Path u v := ⟨eWalk, SimpleGraph.Walk.IsPath.cons
    SimpleGraph.Walk.IsPath.nil (by simp [hT_adj.ne])⟩
  have heq : pT = ePath := hT.isAcyclic.path_unique pT ePath
  have hlen1 : p'.1.length = 1 := by
    have := congrArg (fun r => r.1.length) heq
    simpa [pT, ePath, eWalk] using this
  cases hwalk : p'.1 with
  | nil => simp [hwalk] at hlen1
  | @cons a b c hadj rest =>
    rw [hwalk] at hlen1
    cases rest with
    | nil => exact hG_not hadj
    | cons _ _ => simp at hlen1

/-- **Theorem `thm:tree_influence`** (`main.tex:1310-1354`):
Let `T` be a tree, `G ≤ T` a forest subgraph, and `e = {u, v}` a missing tree edge (`T.Adj u v`,
`¬ G.Adj u v`). Then:
1. Exact tail deficit: `δ_G(r) = ∑_{k ∈ Ω, h_G(k) = ∞} π_k · 1{h_T(k) ≤ r}`.
2. Universal tail deficit: `D_∞(G) = ∑_{k ∈ Ω, h_G(k) = ∞} π_k` (total mass across components).
3. With `C_u = {x : G.Reachable x u}` and `C_v = {y : G.Reachable y v}` (disjoint components):
   `D_∞(G) - D_∞(G + e) = Π_π(C_u, C_v)`,
   `Γ_∞(G, e) = sup_{w ∈ 𝒲} Γ_w(G, e) = Π_π(C_u, C_v)`,
   and `V_∞(G, e) = Π_π(C_u, C_v) / c`. -/
theorem exact_tree_pair_influence
    [Fintype V] {T G : SimpleGraph V} (hT : T.IsTree) (hGT : G ≤ T)
    {u v : V} (hT_adj : T.Adj u v) (hG_not : ¬ G.Adj u v) (c : ℝ) :
    letI := Classical.decRel G.Reachable
    let Ge := addEdge G u v
    let Cu : Finset V := Finset.univ.filter fun x => G.Reachable x u
    let Cv : Finset V := Finset.univ.filter fun y => G.Reachable y v
    -- (1) Exact tail deficit `eq:tree_tail_deficit`
    (∀ r : ℝ, P.tailDeficit T G r =
      ∑ k ∈ P.Ω.filter (fun k => pairDist G k = ⊤),
        if ¬ ltENat r (pairDist T k) then P.π k else 0) ∧
    -- (2) Universal deficit `eq:tree_Dinf`
    P.univDeficit T G = P.separatedMass G ∧
    -- (3) Disjointness of `Cu, Cv`, exact deficit drop `eq:tree_deficit_drop`,
    --     exact universal gain `eq:tree_universal_gain`, and power `eq:tree_power`
    Disjoint Cu Cv ∧
    P.univDeficit T G - P.univDeficit T Ge = P.crossMass Cu Cv ∧
    sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G Ge W.w)) = P.crossMass Cu Cv ∧
    sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G Ge W.w)) / c =
      P.crossMass Cu Cv / c := by
  classical
  intro Ge Cu Cv
  have hnot_uv : ¬ G.Reachable u v := not_reachable_of_missing_tree_edge hT hGT hT_adj hG_not
  have huv : u ≠ v := hT_adj.ne
  have hforest_tail : ∀ {H : SimpleGraph V}, H ≤ T → ∀ r : ℝ,
      P.tailDeficit T H r =
        ∑ k ∈ P.Ω.filter (fun k => pairDist H k = ⊤),
          if ¬ ltENat r (pairDist T k) then P.π k else 0 := by
    intro H hHT r
    unfold tailDeficit tail
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    induction k using Sym2.ind with
    | _ x y =>
      simp only [pairDist_mk]
      by_cases hr : H.Reachable x y
      · have hne : H.edist x y ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr hr
        have heq : H.edist x y = T.edist x y := edist_eq_of_reachable_sub_tree hT hHT hr
        have hneT : T.edist x y ≠ ⊤ := heq ▸ hne
        by_cases hlt : ltENat r (T.edist x y) <;> simp [heq, hneT, hlt]
      · have htop : H.edist x y = ⊤ := SimpleGraph.edist_eq_top_of_not_reachable hr
        simp only [htop, ltENat_top, ↓reduceIte]
        by_cases hlt : ltENat r (T.edist x y) <;> simp [hlt]
  have hforest_Dinf : ∀ {H : SimpleGraph V}, H ≤ T → P.univDeficit T H = P.separatedMass H := by
    intro H hHT
    unfold univDeficit separatedMass
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨r, rfl⟩
      rw [hforest_tail hHT r]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkΩ := (Finset.mem_filter.mp hk).1
      split_ifs <;> linarith [P.π_nonneg hkΩ]
    · let R : ℝ := ((Fintype.card V : ℕ) : ℝ)
      have hle_R : P.separatedMass H ≤ P.tailDeficit T H R := by
        rw [hforest_tail hHT R]
        unfold separatedMass
        refine Finset.sum_le_sum fun k _ => ?_
        have hnot_lt : ¬ ltENat R (pairDist T k) := by
          induction k using Sym2.ind with
          | _ x y =>
            simp only [pairDist_mk]
            have hfin : T.edist x y < ⊤ :=
              lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr (hT.connected x y))
            obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
            have hd_le : T.edist x y ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) :=
              edist_le_card_sub_one T (hT.connected x y)
            have hd_nat : d ≤ Fintype.card V - 1 :=
              ENat.natCast_le_natCast.mp (by rw [hd]; exact hd_le)
            rw [← hd, ltENat_nat]
            have hle_r : (d : ℝ) ≤ (Fintype.card V : ℝ) := by
              exact_mod_cast Nat.le_trans hd_nat (Nat.sub_le _ _)
            show ¬ ((Fintype.card V : ℝ) < (d : ℝ))
            linarith
        simp [hnot_lt]
      exact le_trans hle_R (le_csSup P.tail_diff_bddAbove ⟨R, rfl⟩)
  have hGe_le_T : Ge ≤ T := by
    refine sup_le hGT ?_
    intro a b hab
    have hpair : s(a, b) = s(u, v) := hab.1
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hT_adj
    · exact hT_adj.symm
  have hdisj_uv : Disjoint Cu Cv := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact hnot_uv ((Finset.mem_filter.mp hxu).2.symm.trans (Finset.mem_filter.mp hxv).2)
  have hnewly_iff : ∀ k ∈ P.Ω,
      (pairDist G k = ⊤ ∧ pairDist Ge k < ⊤) ↔ crossesSets Cu Cv k := by
    intro k _
    induction k using Sym2.ind with
    | _ x y =>
      simp only [pairDist_mk, crossesSets_mk, Cu, Cv, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨htop, hfin⟩
        rw [single_edge_edist_update G huv x y, htop, min_eq_right le_top] at hfin
        rcases min_lt_iff.mp hfin with h1 | h2
        · left
          refine ⟨SimpleGraph.edist_ne_top_iff_reachable.mp (fun ht => by simp [ht] at h1),
            (SimpleGraph.edist_ne_top_iff_reachable.mp (fun ht => by simp [ht] at h1)).symm⟩
        · right
          refine ⟨SimpleGraph.edist_ne_top_iff_reachable.mp (fun ht => by simp [ht] at h2),
            (SimpleGraph.edist_ne_top_iff_reachable.mp (fun ht => by simp [ht] at h2)).symm⟩
      · rintro (⟨hxu, hyv⟩ | ⟨hxv, hyu⟩)
        · constructor
          · apply SimpleGraph.edist_eq_top_of_not_reachable
            intro hxy; exact hnot_uv (hxu.symm.trans (hxy.trans hyv))
          · rw [single_edge_edist_update G huv x y]
            have h1 : G.edist x u < ⊤ :=
              lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr hxu)
            have h2 : G.edist v y < ⊤ :=
              lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr hyv.symm)
            have hsum : G.edist x u + 1 + G.edist v y < ⊤ :=
              ENat.add_lt_top.mpr ⟨ENat.add_lt_top.mpr ⟨h1, ENat.one_lt_top⟩, h2⟩
            exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) hsum
        · constructor
          · apply SimpleGraph.edist_eq_top_of_not_reachable
            intro hxy; exact hnot_uv (hyu.symm.trans (hxy.symm.trans hxv))
          · rw [single_edge_edist_update G huv x y]
            have h1 : G.edist x v < ⊤ :=
              lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr hxv)
            have h2 : G.edist u y < ⊤ :=
              lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr hyu.symm)
            have hsum : G.edist x v + 1 + G.edist u y < ⊤ :=
              ENat.add_lt_top.mpr ⟨ENat.add_lt_top.mpr ⟨h1, ENat.one_lt_top⟩, h2⟩
            exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) hsum
  have hnewly_eq : P.newlyConnected G Ge = P.Ω.filter (crossesSets Cu Cv) := by
    ext k; simp only [newlyConnected, Finset.mem_filter]
    exact ⟨fun ⟨hk, h⟩ => ⟨hk, (hnewly_iff k hk).mp h⟩,
           fun ⟨hk, h⟩ => ⟨hk, (hnewly_iff k hk).mpr h⟩⟩
  have hsep_drop : P.separatedMass G - P.separatedMass Ge = P.crossMass Cu Cv := by
    unfold separatedMass crossMass
    rw [← hnewly_eq]
    have hdisj : Disjoint (P.Ω.filter (fun k => pairDist Ge k = ⊤)) (P.newlyConnected G Ge) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2.2
      rw [e1] at e2; exact lt_irrefl ⊤ e2
    have hunion : P.Ω.filter (fun k => pairDist Ge k = ⊤) ∪ P.newlyConnected G Ge
        = P.Ω.filter (fun k => pairDist G k = ⊤) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, newlyConnected]
      constructor
      · rintro (⟨hk, hGe⟩ | ⟨hk, hG, _⟩)
        · refine ⟨hk, top_unique ?_⟩
          have hd : pairDist Ge k ≤ pairDist G k := by
            induction k using Sym2.ind with | _ x y => exact edist_anti_graph (le_addEdge G u v) x y
          rwa [hGe] at hd
        · exact ⟨hk, hG⟩
      · rintro ⟨hk, hG⟩
        by_cases hGe : pairDist Ge k = ⊤
        · exact Or.inl ⟨hk, hGe⟩
        · exact Or.inr ⟨hk, hG, lt_top_iff_ne_top.mpr hGe⟩
    rw [← hunion, Finset.sum_union hdisj]
    ring
  have hgamma_inf :
      sSup (Set.range (fun W : AdmissibleProfile => P.repairGain G Ge W.w)) = P.crossMass Cu Cv := by
    rw [P.worst_profile_action_gain (le_addEdge G u v)]
    have hdiff_eq : ∀ r : ℝ, P.tail G r - P.tail Ge r =
        ∑ k ∈ P.newlyConnected G Ge, if ¬ ltENat r (pairDist T k) then P.π k else 0 := by
      intro r
      have h1 := hforest_tail hGT r
      have h2 := hforest_tail hGe_le_T r
      have hsub_eq : P.tail G r - P.tail Ge r = P.tailDeficit T G r - P.tailDeficit T Ge r := by
        unfold tailDeficit; ring
      rw [hsub_eq, h1, h2]
      have hdisj : Disjoint (P.Ω.filter (fun k => pairDist Ge k = ⊤)) (P.newlyConnected G Ge) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        have e1 : pairDist Ge k = ⊤ := (Finset.mem_filter.mp hk1).2
        have e2 : pairDist Ge k < ⊤ := (Finset.mem_filter.mp hk2).2.2
        rw [e1] at e2; exact lt_irrefl ⊤ e2
      have hunion : P.Ω.filter (fun k => pairDist Ge k = ⊤) ∪ P.newlyConnected G Ge
          = P.Ω.filter (fun k => pairDist G k = ⊤) := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter, newlyConnected]
        constructor
        · rintro (⟨hk, hGe⟩ | ⟨hk, hG, _⟩)
          · refine ⟨hk, top_unique ?_⟩
            have hd : pairDist Ge k ≤ pairDist G k := by
              induction k using Sym2.ind with | _ x y => exact edist_anti_graph (le_addEdge G u v) x y
            rwa [hGe] at hd
          · exact ⟨hk, hG⟩
        · rintro ⟨hk, hG⟩
          by_cases hGe : pairDist Ge k = ⊤
          · exact Or.inl ⟨hk, hGe⟩
          · exact Or.inr ⟨hk, hG, lt_top_iff_ne_top.mpr hGe⟩
      rw [← hunion, Finset.sum_union hdisj]; ring
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨r, rfl⟩
      dsimp only
      rw [hdiff_eq r]
      unfold crossMass; rw [← hnewly_eq]
      refine Finset.sum_le_sum fun k hk => ?_
      split_ifs <;> linarith [P.π_nonneg (Finset.mem_filter.mp hk).1]
    · let R : ℝ := ((Fintype.card V : ℕ) : ℝ)
      have hle_R : P.crossMass Cu Cv ≤ P.tail G R - P.tail Ge R := by
        rw [hdiff_eq R]
        unfold crossMass; rw [← hnewly_eq]
        refine Finset.sum_le_sum fun k _ => ?_
        have hnot_lt : ¬ ltENat R (pairDist T k) := by
          induction k using Sym2.ind with
          | _ x y =>
            simp only [pairDist_mk]
            have hfin : T.edist x y < ⊤ :=
              lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr (hT.connected x y))
            obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
            have hd_le : T.edist x y ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) :=
              edist_le_card_sub_one T (hT.connected x y)
            have hd_nat : d ≤ Fintype.card V - 1 :=
              ENat.natCast_le_natCast.mp (by rw [hd]; exact hd_le)
            rw [← hd, ltENat_nat]
            have hle_r : (d : ℝ) ≤ (Fintype.card V : ℝ) := by
              exact_mod_cast Nat.le_trans hd_nat (Nat.sub_le _ _)
            show ¬ ((Fintype.card V : ℝ) < (d : ℝ))
            linarith
        simp [hnot_lt]
      exact le_trans hle_R (le_csSup P.tail_diff_bddAbove ⟨R, rfl⟩)
  refine ⟨hforest_tail hGT, hforest_Dinf hGT, hdisj_uv, ?_, hgamma_inf, by rw [hgamma_inf]⟩
  rw [hforest_Dinf hGT, hforest_Dinf hGe_le_T, hsep_drop]

/-! ### Corollary `cor:tree_product_mass` (`main.tex:1357-1381`) -/

/-- All unordered distinct vertex pairs `Ω_all = {{x, y} : x ≠ y}`. -/
def allDistinctPairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter fun k => ¬ k.IsDiag

/-- Bijection between `A ×ˢ B` (for disjoint `A, B`) and `(allDistinctPairs V).filter (crossesSets A B)`. -/
lemma sum_crossSets_allPairs [Fintype V] {A B : Finset V} (hdisj : Disjoint A B)
    (f : Sym2 V → ℝ) :
    ∑ k ∈ (allDistinctPairs V).filter (crossesSets A B), f k =
      ∑ x ∈ A, ∑ y ∈ B, f s(x, y) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    have hne : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
    simp only [allDistinctPairs, Finset.mem_filter, Finset.mem_univ, true_and, crossesSets_mk]
    exact ⟨by simp [hne], Or.inl ⟨hx, hy⟩⟩
  · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hx₂, hy₂⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hdisj hx₁ hy₂)
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, hcr⟩
    induction k using Sym2.ind with
    | _ x y =>
      simp only [crossesSets_mk] at hcr
      rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, Sym2.eq_swap⟩
  · intro _ _; rfl

/-- **Corollary `cor:tree_product_mass`** (`main.tex:1357-1381`):
Under all-pairs product-form demand `π_{x,y} = μ_x μ_y / Z_μ` and disjoint `A, B ⊆ V`,
`Π_π(A, B) = μ(A) μ(B) / Z_μ`. Under uniform all-pairs demand `π_k = 1 / C(n, 2)`,
`Π_π(A, B) = |A| |B| / C(n, 2)`. -/
theorem tree_product_and_uniform_mass
    [Fintype V] (hΩ : P.Ω = allDistinctPairs V) {A B : Finset V} (hdisj : Disjoint A B) :
    (∀ (μ : V → ℝ) (Z : ℝ),
      (∀ x y : V, x ≠ y → P.π s(x, y) = μ x * μ y / Z) →
      P.crossMass A B = (∑ x ∈ A, μ x) * (∑ y ∈ B, μ y) / Z) ∧
    ((∀ k ∈ P.Ω, P.π k = 1 / (Nat.choose (Fintype.card V) 2 : ℝ)) →
      P.crossMass A B = ((A.card : ℝ) * (B.card : ℝ)) / (Nat.choose (Fintype.card V) 2 : ℝ)) := by
  constructor
  · intro μ Z hπ
    unfold crossMass
    rw [hΩ, sum_crossSets_allPairs hdisj]
    have hcongr : ∑ x ∈ A, ∑ y ∈ B, P.π s(x, y) = ∑ x ∈ A, ∑ y ∈ B, (μ x * μ y / Z) := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      have hne : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
      exact hπ x y hne
    rw [hcongr]
    simp_rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
  · intro hunif
    unfold crossMass
    rw [hΩ, sum_crossSets_allPairs hdisj]
    have hcongr : ∑ x ∈ A, ∑ y ∈ B, P.π s(x, y) =
        ∑ _x ∈ A, ∑ _y ∈ B, (1 / (Nat.choose (Fintype.card V) 2 : ℝ)) := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      have hne : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
      have hmem : s(x, y) ∈ P.Ω := by
        rw [hΩ]; simp [allDistinctPairs, hne]
      exact hunif s(x, y) hmem
    rw [hcongr]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring

/-! ### Theorem `thm:tree_tight` (`main.tex:1384-1418`) -/

/-- Superadditivity of `x ↦ C(x + 1, 2) = x(x + 1)/2` on `ℕ`:
for any finite family of nonnegative integers `x_i` summing to `q`,
`∑ C(x_i + 1, 2) ≤ C(q + 1, 2)`. -/
lemma sum_choose_succ_le_choose_sum {ι : Type*} (s : Finset ι) (x : ι → ℕ) :
    ∑ i ∈ s, Nat.choose (x i + 1) 2 ≤ Nat.choose ((∑ i ∈ s, x i) + 1) 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    set S := ∑ i ∈ t, x i
    have hstep : Nat.choose (x a + 1) 2 + Nat.choose (S + 1) 2 ≤ Nat.choose (x a + S + 1) 2 := by
      have h2 : ∀ k : ℕ, 2 * Nat.choose (k + 1) 2 = k * (k + 1) := fun k => by
        rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]
        have heven : 2 ∣ (k + 1) * k := Nat.even_mul_pred_self (k + 1) |>.two_dvd
        rw [Nat.mul_div_cancel' heven]; ring
      have hineq : 2 * (Nat.choose (x a + 1) 2 + Nat.choose (S + 1) 2)
          ≤ 2 * Nat.choose (x a + S + 1) 2 := by
        rw [mul_add, h2 (x a), h2 S, h2 (x a + S)]
        nlinarith
      omega
    omega

/-- Every finite tree `T` on `n` vertices contains a connected vertex subset `S` of every
cardinality `1 ≤ m ≤ n`. -/
lemma tree_exists_connected_subset
    [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {m : ℕ}
    (hm_pos : 1 ≤ m) (hm_le : m ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = m ∧ (T.induce (S : Set V)).Connected := by
  classical
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm_pos
  have hq_le : q + 1 ≤ Fintype.card V := by omega
  suffices h : ∀ k : ℕ, k + 1 ≤ Fintype.card V →
      ∃ S : Finset V, S.card = k + 1 ∧ (T.induce (S : Set V)).Connected by
    obtain ⟨S, hSc, hSconn⟩ := h q hq_le
    exact ⟨S, by omega, hSconn⟩
  intro k
  induction k with
  | zero =>
    intro hle
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    refine ⟨{v0}, by simp, ?_⟩
    haveI : Nonempty (({v0} : Finset V) : Set V) := ⟨⟨v0, by simp⟩⟩
    exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => by
      have hx' : x = v0 := Finset.mem_singleton.mp (Finset.mem_coe.mp hx)
      have hy' : y = v0 := Finset.mem_singleton.mp (Finset.mem_coe.mp hy)
      subst hx'; subst hy'
      exact SimpleGraph.Reachable.refl _⟩
  | succ k ih =>
    intro hle
    obtain ⟨S, hScard, hSconn⟩ := ih (by omega)
    have hS_ne_univ : S ≠ Finset.univ := by
      intro heq; rw [heq, Finset.card_univ] at hScard; omega
    obtain ⟨w, hw_not⟩ : ∃ w : V, w ∉ S := by
      by_contra hall; push Not at hall
      exact hS_ne_univ (Finset.eq_univ_of_forall hall)
    obtain ⟨s0, hs0⟩ : ∃ s0 : V, s0 ∈ S := Finset.card_pos.mp (by omega)
    obtain ⟨p⟩ := hT.connected s0 w
    have hex_cross : ∀ {a b : V} (q : T.Walk a b), a ∈ S → b ∉ S →
        ∃ u ∈ S, ∃ v ∉ S, T.Adj u v := by
      intro a b q ha hb
      induction q with
      | nil => exact (hb ha).elim
      | @cons x y z hadj rest ih_w =>
        by_cases hy : y ∈ S
        · exact ih_w hy hb
        · exact ⟨x, ha, y, hy, hadj⟩
    obtain ⟨u, huS, v, hvNotS, huv_adj⟩ := hex_cross p hs0 hw_not
    set S' : Finset V := insert v S
    refine ⟨S', by rw [Finset.card_insert_of_notMem hvNotS, hScard], ?_⟩
    have huS' : u ∈ (S' : Set V) := Finset.mem_coe.mpr (Finset.mem_insert_of_mem huS)
    have : Nonempty (S' : Set V) := ⟨⟨u, huS'⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
    have hreach_to_u : ∀ (x : V) (hx : x ∈ (S' : Set V)),
        (T.induce (S' : Set V)).Reachable ⟨x, hx⟩ ⟨u, huS'⟩ := by
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxS
      · exact SimpleGraph.Adj.reachable huv_adj.symm
      · obtain ⟨wp⟩ := hSconn ⟨x, Finset.mem_coe.mpr hxS⟩ ⟨u, Finset.mem_coe.mpr huS⟩
        let inc : (T.induce (S : Set V)) →g (T.induce (S' : Set V)) :=
          ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp z.2))⟩,
            fun h => h⟩
        exact ⟨wp.map inc⟩
    exact (hreach_to_u a ha).trans (hreach_to_u b hb).symm

/-- Number of edges of a forest `G` (`G.IsAcyclic`) satisfies `|E(G)| + #components = |V|`. -/
lemma acyclic_edge_card_eq_sum_comp_sub_one
    [Fintype V] (G : SimpleGraph V) (hacyc : G.IsAcyclic) [DecidableRel G.Adj]
    [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent] :
    G.edgeFinset.card + Fintype.card G.ConnectedComponent = Fintype.card V := by
  classical
  generalize hm : G.edgeFinset.card = m
  induction m generalizing G with
  | zero =>
    have hbot : G = ⊥ := by
      ext x y
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hmem : s(x, y) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    subst hbot
    have hbij : Function.Bijective (⊥ : SimpleGraph V).connectedComponentMk := by
      constructor
      · intro x y h
        have hr := SimpleGraph.ConnectedComponent.exact h
        obtain ⟨p⟩ := hr
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim hadj
      · intro c
        induction c using SimpleGraph.ConnectedComponent.ind with | _ x => exact ⟨x, rfl⟩
    rw [zero_add, (Fintype.card_of_bijective hbij).symm]
  | succ k ih =>
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hacyc' : G'.IsAcyclic := fun x p hp =>
        hacyc (p.map (SimpleGraph.Hom.ofLE hle))
          ((SimpleGraph.Walk.isCycle_mapLe hle).mpr hp)
      have hedge' : G'.edgeFinset = G.edgeFinset.erase s(u, v) := by
        ext e'
        simp only [G', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
          Set.mem_diff, Set.mem_singleton_iff, Finset.mem_erase]
        tauto
      have hcard_e' : G'.edgeFinset.card = k := by
        rw [hedge', Finset.card_erase_of_mem he, hm]; omega
      have hG_eq : addEdge G' u v = G := by
        ext a b
        simp only [addEdge, G', SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, SimpleGraph.fromEdgeSet_adj]
        constructor
        · rintro (⟨h1, _⟩ | ⟨heq, _⟩)
          · exact h1
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj
            · exact hadj.symm
        · intro hab
          by_cases hpair : s(a, b) = s(u, v)
          · exact Or.inr ⟨hpair, hab.ne⟩
          · exact Or.inl ⟨hab, hpair⟩
      have hnot_uv : ¬ G'.Reachable u v := by
        intro hr
        obtain ⟨p⟩ := hr
        let p' := p.toPath
        let pG : G.Walk u v := p'.1.map (SimpleGraph.Hom.ofLE hle)
        have hpG_path : pG.IsPath := p'.2.map (f := SimpleGraph.Hom.ofLE hle) Function.injective_id
        have hnot_in : s(u, v) ∉ pG.reverse.edges := by
          intro hmem
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, SimpleGraph.Walk.edges_map] at hmem
          rcases List.mem_map.mp hmem with ⟨e0, he0, he0_eq⟩
          have he0_adj : e0 ∈ G'.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet _ he0
          have he0_ne : e0 ≠ s(u, v) := by
            simp only [G', SimpleGraph.edgeSet_deleteEdges, Set.mem_diff,
              Set.mem_singleton_iff] at he0_adj
            exact he0_adj.2
          have : e0 = s(u, v) := by simpa using he0_eq
          exact he0_ne this
        have hcyc : (SimpleGraph.Walk.cons hadj pG.reverse).IsCycle :=
          (SimpleGraph.Walk.cons_isCycle_iff pG.reverse hadj).mpr ⟨hpG_path.reverse, hnot_in⟩
        exact hacyc _ hcyc
      let f : G'.ConnectedComponent → G.ConnectedComponent :=
        SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
      let cu := G'.connectedComponentMk u
      let cv := G'.connectedComponentMk v
      have hcu_ne_cv : cu ≠ cv := fun h => hnot_uv (SimpleGraph.ConnectedComponent.exact h)
      have hf_eq : f cu = f cv := by
        change G.connectedComponentMk u = G.connectedComponentMk v
        exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      have hreach_G_iff : ∀ x y : V, G.Reachable x y ↔
          G'.Reachable x y ∨ (G'.Reachable x u ∧ G'.Reachable v y) ∨
            (G'.Reachable x v ∧ G'.Reachable u y) := by
        intro x y
        constructor
        · intro hr
          have hfin : (addEdge G' u v).edist x y < ⊤ := by
            rw [hG_eq]; exact lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr hr)
          rw [single_edge_edist_update G' hadj.ne x y] at hfin
          rcases min_lt_iff.mp hfin with h0 | h12
          · exact Or.inl (SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt h0))
          · rcases min_lt_iff.mp h12 with h1 | h2
            · exact Or.inr (Or.inl ⟨
                SimpleGraph.edist_ne_top_iff_reachable.mp (fun ht => by simp [ht] at h1),
                SimpleGraph.edist_ne_top_iff_reachable.mp (fun ht => by simp [ht] at h1)⟩)
            · exact Or.inr (Or.inr ⟨
                SimpleGraph.edist_ne_top_iff_reachable.mp (fun ht => by simp [ht] at h2),
                SimpleGraph.edist_ne_top_iff_reachable.mp (fun ht => by simp [ht] at h2)⟩)
        · rintro (h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h0.mono hle
          · exact (h1.mono hle).trans (hadj.reachable.trans (h2.mono hle))
          · exact (h1.mono hle).trans (hadj.symm.reachable.trans (h2.mono hle))
      have hbij : Function.Bijective (fun c : {c : G'.ConnectedComponent // c ≠ cv} => f c.1) := by
        constructor
        · intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
          apply Subtype.ext
          induction c₁ using SimpleGraph.ConnectedComponent.ind with
          | _ x =>
            induction c₂ using SimpleGraph.ConnectedComponent.ind with
            | _ y =>
              have hxy : G.Reachable x y := SimpleGraph.ConnectedComponent.exact heq
              rcases (hreach_G_iff x y).mp hxy with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact SimpleGraph.ConnectedComponent.eq.mpr h0
              · exact False.elim (hc₂ (SimpleGraph.ConnectedComponent.eq.mpr h2.symm))
              · exact False.elim (hc₁ (SimpleGraph.ConnectedComponent.eq.mpr h1))
        · intro c
          induction c using SimpleGraph.ConnectedComponent.ind with
          | _ x =>
            by_cases hx : G'.connectedComponentMk x = cv
            · refine ⟨⟨cu, hcu_ne_cv⟩, ?_⟩
              calc f cu = f cv := hf_eq
                _ = f (G'.connectedComponentMk x) := by rw [← hx]
                _ = G.connectedComponentMk x := rfl
            · exact ⟨⟨G'.connectedComponentMk x, hx⟩, rfl⟩
      have hcard_cc : Fintype.card G'.ConnectedComponent = Fintype.card G.ConnectedComponent + 1 := by
        have hsub_card : Fintype.card {c : G'.ConnectedComponent // c ≠ cv}
            = Fintype.card G.ConnectedComponent := Fintype.card_of_bijective hbij
        have hcompl : Fintype.card {c : G'.ConnectedComponent // c ≠ cv} + 1
            = Fintype.card G'.ConnectedComponent := by
          have hsum := Fintype.card_subtype_compl (fun c : G'.ConnectedComponent => c = cv)
          have h1 : Fintype.card {c : G'.ConnectedComponent // c = cv} = 1 :=
            Fintype.card_unique
          have hpos : 1 ≤ Fintype.card G'.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cv⟩
          change Fintype.card {c : G'.ConnectedComponent // ¬ (c = cv)} + 1 = _
          omega
        omega
      have ih' := ih G' hacyc' hcard_e'
      have hcard_eq_G' : Fintype.card G'.ConnectedComponent = Fintype.card G.ConnectedComponent + 1 := hcard_cc
      omega

/-- Exact algebraic equivalence for the closed-form optimal tree repair count (`eq:tree_exact_time`):
for `n ≥ 2`, `0 ≤ ε < 1`, and `q : ℕ`,
`1 - C(q + 1, 2) / C(n, 2) ≤ ε ↔ ⌈(√(1 + 4(1 - ε) n (n - 1)) - 1) / 2⌉ ≤ q`. -/
theorem tree_optimal_count_iff
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (q : ℕ) :
    1 - (Nat.choose (q + 1) 2 : ℝ) / (Nat.choose n 2 : ℝ) ≤ ε ↔
      Nat.ceil ((Real.sqrt (1 + 4 * (1 - ε) * (n : ℝ) * ((n : ℝ) - 1)) - 1) / 2) ≤ q := by
  have hchoose_real : ∀ k : ℕ, (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    intro k
    rw [Nat.choose_two_right]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have heven : 2 ∣ (m + 1) * m := Nat.even_mul_pred_self (m + 1) |>.two_dvd
      have hcast : (((m + 1) * m / 2 : ℕ) : ℝ) * 2 = (((m + 1) * m : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel heven
      push_cast at hcast ⊢
      linarith
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcn_pos : 0 < (Nat.choose n 2 : ℝ) := by
    rw [hchoose_real n]; nlinarith
  have hrad_nn : 0 ≤ 1 + 4 * (1 - ε) * (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : 0 < 1 - ε := by linarith
    have h2 : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have h3 : 0 < 4 * (1 - ε) * ((n : ℝ) * ((n : ℝ) - 1)) := by positivity
    linarith
  rw [Nat.ceil_le]
  have hiff1 : 1 - (Nat.choose (q + 1) 2 : ℝ) / (Nat.choose n 2 : ℝ) ≤ ε ↔
      (1 - ε) * (Nat.choose n 2 : ℝ) ≤ (Nat.choose (q + 1) 2 : ℝ) := by
    constructor <;> intro h
    · have : 1 - ε ≤ (Nat.choose (q + 1) 2 : ℝ) / (Nat.choose n 2 : ℝ) := by linarith
      exact (le_div_iff₀ hcn_pos).mp this
    · have : 1 - ε ≤ (Nat.choose (q + 1) 2 : ℝ) / (Nat.choose n 2 : ℝ) :=
        (le_div_iff₀ hcn_pos).mpr h
      linarith
  rw [hiff1, hchoose_real n, hchoose_real (q + 1)]
  push_cast
  have h2q1_nn : (0 : ℝ) ≤ 2 * (q : ℝ) + 1 := by positivity
  constructor
  · intro hle
    have hsq : 1 + 4 * (1 - ε) * (n : ℝ) * ((n : ℝ) - 1) ≤ (2 * (q : ℝ) + 1) ^ 2 := by nlinarith
    have hsqrt : Real.sqrt (1 + 4 * (1 - ε) * (n : ℝ) * ((n : ℝ) - 1)) ≤ 2 * (q : ℝ) + 1 := by
      calc Real.sqrt (1 + 4 * (1 - ε) * (n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.sqrt ((2 * (q : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * (q : ℝ) + 1 := Real.sqrt_sq h2q1_nn
    linarith
  · intro hle
    have hsqrt : Real.sqrt (1 + 4 * (1 - ε) * (n : ℝ) * ((n : ℝ) - 1)) ≤ 2 * (q : ℝ) + 1 := by
      linarith
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt
    rw [Real.mul_self_sqrt hrad_nn] at hsq
    nlinarith

/-- **Theorem `thm:tree_tight`** (`main.tex:1384-1418`):
On any healthy tree `T` with `n ≥ 2` vertices under the uniform all-pairs demand prior:
1. Every `q`-edge forest subgraph `G ≤ T` satisfies `D_∞(G) ≥ 1 - C(q + 1, 2) / C(n, 2)`.
2. For every `q ≤ n - 1`, there EXISTS a `q`-edge subgraph `G_q ≤ T` attaining exact equality
   `D_∞(G_q) = 1 - C(q + 1, 2) / C(n, 2)`. -/
theorem tight_complete_failure_tree_speed_limit
    [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V)
    (hΩ : P.Ω = allDistinctPairs V)
    (hunif : ∀ k ∈ P.Ω, P.π k = 1 / (Nat.choose (Fintype.card V) 2 : ℝ)) :
    -- (1) Lower bound for every `q`-edge forest `G ≤ T`
    (∀ (G : SimpleGraph V) [DecidableRel G.Adj], G ≤ T →
      let q := G.edgeFinset.card
      1 - (Nat.choose (q + 1) 2 : ℝ) / (Nat.choose (Fintype.card V) 2 : ℝ)
        ≤ P.univDeficit T G) ∧
    -- (2) Exact attainment on EVERY tree `T` for every `q ≤ n - 1`
    (∀ q : ℕ, q ≤ Fintype.card V - 1 →
      ∃ (Gq : SimpleGraph V) (_ : DecidableRel Gq.Adj),
        Gq ≤ T ∧ Gq.edgeFinset.card = q ∧
        P.univDeficit T Gq =
          1 - (Nat.choose (q + 1) 2 : ℝ) / (Nat.choose (Fintype.card V) 2 : ℝ)) := by
  classical
  have hchoose_pos : 0 < (Nat.choose (Fintype.card V) 2 : ℝ) := by
    have : 0 < Nat.choose (Fintype.card V) 2 := Nat.choose_pos hn
    exact_mod_cast this
  have hDinf_formula : ∀ (G : SimpleGraph V), G ≤ T →
      P.univDeficit T G =
        1 - (∑ c : G.ConnectedComponent,
              (Nat.choose (Finset.univ.filter fun x : V => G.connectedComponentMk x = c).card 2 : ℝ))
            / (Nat.choose (Fintype.card V) 2 : ℝ) := by
    intro G hGT
    have hD_sep : P.univDeficit T G = P.separatedMass G := by
      have htail_G : ∀ r : ℝ, P.tailDeficit T G r =
          ∑ k ∈ P.Ω.filter (fun k => pairDist G k = ⊤),
            if ¬ ltENat r (pairDist T k) then P.π k else 0 := by
        intro r
        unfold tailDeficit tail
        rw [← Finset.sum_sub_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        induction k using Sym2.ind with
        | _ x y =>
          simp only [pairDist_mk]
          by_cases hr : G.Reachable x y
          · have hne : G.edist x y ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr hr
            have heq : G.edist x y = T.edist x y := edist_eq_of_reachable_sub_tree hT hGT hr
            have hneT : T.edist x y ≠ ⊤ := heq ▸ hne
            by_cases hlt : ltENat r (T.edist x y) <;> simp [heq, hneT, hlt]
          · have htop : G.edist x y = ⊤ := SimpleGraph.edist_eq_top_of_not_reachable hr
            simp only [htop, ltENat_top, ↓reduceIte]
            by_cases hlt : ltENat r (T.edist x y) <;> simp [hlt]
      unfold univDeficit separatedMass
      apply le_antisymm
      · apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨r, rfl⟩
        rw [htail_G r]
        refine Finset.sum_le_sum fun k hk => ?_
        split_ifs <;> linarith [P.π_nonneg (Finset.mem_filter.mp hk).1]
      · let R : ℝ := ((Fintype.card V : ℕ) : ℝ)
        have hle_R : P.separatedMass G ≤ P.tailDeficit T G R := by
          rw [htail_G R]; unfold separatedMass
          refine Finset.sum_le_sum fun k _ => ?_
          have hnot_lt : ¬ ltENat R (pairDist T k) := by
            induction k using Sym2.ind with
            | _ x y =>
              simp only [pairDist_mk]
              have hfin : T.edist x y < ⊤ :=
                lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr (hT.connected x y))
              obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
              have hd_nat : d ≤ Fintype.card V - 1 :=
                ENat.natCast_le_natCast.mp (by rw [hd]; exact edist_le_card_sub_one T (hT.connected x y))
              rw [← hd, ltENat_nat]
              have hle_r : (d : ℝ) ≤ (Fintype.card V : ℝ) := by
                exact_mod_cast Nat.le_trans hd_nat (Nat.sub_le _ _)
              show ¬ ((Fintype.card V : ℝ) < (d : ℝ))
              linarith
          simp [hnot_lt]
        exact le_trans hle_R (le_csSup P.tail_diff_bddAbove ⟨R, rfl⟩)
    rw [hD_sep]
    have hcomp_sum : P.separatedMass G =
        1 - ∑ k ∈ P.Ω.filter (fun k => pairDist G k ≠ ⊤), P.π k := by
      unfold separatedMass
      have hpart := Finset.sum_filter_add_sum_filter_not P.Ω (fun k => pairDist G k = ⊤) P.π
      rw [P.hπ_sum] at hpart
      linarith
    rw [hcomp_sum]
    congr 1
    have hsum_unif : ∑ k ∈ P.Ω.filter (fun k => pairDist G k ≠ ⊤), P.π k
        = ((P.Ω.filter (fun k => pairDist G k ≠ ⊤)).card : ℝ) / (Nat.choose (Fintype.card V) 2 : ℝ) := by
      have hcongr : ∑ k ∈ P.Ω.filter (fun k => pairDist G k ≠ ⊤), P.π k
          = ∑ _k ∈ P.Ω.filter (fun k => pairDist G k ≠ ⊤), (1 / (Nat.choose (Fintype.card V) 2 : ℝ)) :=
        Finset.sum_congr rfl fun k hk => hunif k (Finset.mem_filter.mp hk).1
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum_unif]
    congr 1
    let compSet (c : G.ConnectedComponent) : Finset V :=
      Finset.univ.filter fun x : V => G.connectedComponentMk x = c
    let compPairs (c : G.ConnectedComponent) : Finset (Sym2 V) :=
      (allDistinctPairs V).filter fun k =>
        Sym2.lift ⟨fun x y => x ∈ compSet c ∧ y ∈ compSet c, fun _ _ => propext and_comm⟩ k
    have hcard_pairs : ∀ c : G.ConnectedComponent,
        (compPairs c).card = Nat.choose (compSet c).card 2 := by
      intro c
      rw [← Finset.card_powersetCard]
      refine Finset.card_bij (fun k _ => k.toFinset) ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hk_all, hmem⟩
        induction k using Sym2.ind with
        | _ x y =>
          have hne : x ≠ y := by
            have := (Finset.mem_filter.mp hk_all).2
            intro h; subst h; exact this (by simp)
          simp only [Finset.mem_powersetCard, Sym2.toFinset_mk_eq]
          refine ⟨?_, Finset.card_pair hne⟩
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> [exact hmem.1; exact hmem.2]
      · intro k₁ hk₁ k₂ hk₂ heq
        induction k₁ using Sym2.ind with
        | _ x₁ y₁ =>
          induction k₂ using Sym2.ind with
          | _ x₂ y₂ =>
            simp only [Sym2.toFinset_mk_eq] at heq
            have hmem1 : x₁ ∈ ({x₂, y₂} : Finset V) := heq ▸ Finset.mem_insert_self _ _
            have hmem2 : y₁ ∈ ({x₂, y₂} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hne1 : x₁ ≠ y₁ := by
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁).1).2
              intro h; subst h; exact this (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
            rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
            · exact (hne1 rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hne1 rfl).elim
      · intro s hs
        rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard2⟩
        obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp hcard2
        refine ⟨s(x, y), ?_, by ext z; simp⟩
        simp only [compPairs, allDistinctPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by simp [hne], ⟨hsub (Finset.mem_insert_self _ _),
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩⟩
    have hdisj_cp : Set.PairwiseDisjoint (Finset.univ : Finset G.ConnectedComponent) compPairs := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      induction k using Sym2.ind with
      | _ x y =>
        have hx1 : G.connectedComponentMk x = c₁ :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hk1).2.1).2
        have hx2 : G.connectedComponentMk x = c₂ :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hk2).2.1).2
        exact hne (hx1.symm.trans hx2)
    have hunion_cp : Finset.univ.biUnion compPairs = P.Ω.filter (fun k => pairDist G k ≠ ⊤) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, hΩ]
      induction k using Sym2.ind with
      | _ x y =>
        simp only [compPairs, compSet, pairDist_mk, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c, hnd, hxc, hyc⟩
          refine ⟨hnd, SimpleGraph.edist_ne_top_iff_reachable.mpr ?_⟩
          exact SimpleGraph.ConnectedComponent.exact (hxc.trans hyc.symm)
        · rintro ⟨hnd, hfin⟩
          have hr : G.Reachable x y := SimpleGraph.edist_ne_top_iff_reachable.mp hfin
          exact ⟨G.connectedComponentMk x, hnd, rfl, (SimpleGraph.ConnectedComponent.eq.mpr hr).symm⟩
    have hcard_eq : (P.Ω.filter (fun k => pairDist G k ≠ ⊤)).card
        = ∑ c : G.ConnectedComponent, Nat.choose (compSet c).card 2 := by
      rw [← hunion_cp, Finset.card_biUnion hdisj_cp]
      exact Finset.sum_congr rfl fun c _ => hcard_pairs c
    rw [hcard_eq]
    push_cast
    rfl
  constructor
  · intro G _ hGT
    dsimp only
    rw [hDinf_formula G hGT]
    have hacyc : G.IsAcyclic := fun x p hp =>
      hT.isAcyclic (p.map (SimpleGraph.Hom.ofLE hGT))
        ((SimpleGraph.Walk.isCycle_mapLe hGT).mpr hp)
    let compCard (c : G.ConnectedComponent) : ℕ :=
      (Finset.univ.filter fun x : V => G.connectedComponentMk x = c).card
    have hcomp_pos : ∀ c : G.ConnectedComponent, 1 ≤ compCard c := by
      intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ x => exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
    have hsum_card : ∑ c : G.ConnectedComponent, compCard c = Fintype.card V := by
      have := Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa [compCard] using this.symm
    have hedge_cc := acyclic_edge_card_eq_sum_comp_sub_one G hacyc
    have hsum_sub1 : ∑ c : G.ConnectedComponent, (compCard c - 1) = G.edgeFinset.card := by
      have hadd : (∑ c : G.ConnectedComponent, (compCard c - 1)) + Fintype.card G.ConnectedComponent
          = ∑ c : G.ConnectedComponent, compCard c := by
        have h1 : Fintype.card G.ConnectedComponent = ∑ _c : G.ConnectedComponent, 1 := by simp
        rw [h1, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hcomp_pos c)
      omega
    have hsum_choose_nat : ∑ c : G.ConnectedComponent, Nat.choose (compCard c) 2
        ≤ Nat.choose (G.edgeFinset.card + 1) 2 := by
      have hrew : ∑ c : G.ConnectedComponent, Nat.choose (compCard c) 2
          = ∑ c : G.ConnectedComponent, Nat.choose ((compCard c - 1) + 1) 2 :=
        Finset.sum_congr rfl fun c _ => by rw [Nat.sub_add_cancel (hcomp_pos c)]
      rw [hrew, ← hsum_sub1]
      exact sum_choose_succ_le_choose_sum Finset.univ (fun c => compCard c - 1)
    have hsum_choose_real :
        (∑ c : G.ConnectedComponent, (Nat.choose (compCard c) 2 : ℝ))
          ≤ (Nat.choose (G.edgeFinset.card + 1) 2 : ℝ) := by
      exact_mod_cast hsum_choose_nat
    have hdiv_le := div_le_div_of_nonneg_right hsum_choose_real (le_of_lt hchoose_pos)
    linarith
  · intro q hq
    obtain ⟨S, hScard, hSconn⟩ := tree_exists_connected_subset hT (by omega : 1 ≤ q + 1) (by omega)
    let Gq : SimpleGraph V := {
      Adj := fun x y => T.Adj x y ∧ x ∈ S ∧ y ∈ S
      symm := ⟨fun _ _ ⟨h, hx, hy⟩ => ⟨h.symm, hy, hx⟩⟩
      loopless := ⟨fun x ⟨h, _, _⟩ => T.loopless.irrefl x h⟩
    }
    have hGq_le : Gq ≤ T := fun _ _ h => h.1
    have hacyc_q : Gq.IsAcyclic := fun x p hp =>
      hT.isAcyclic (p.map (SimpleGraph.Hom.ofLE hGq_le))
        ((SimpleGraph.Walk.isCycle_mapLe hGq_le).mpr hp)
    obtain ⟨s0, hs0⟩ : ∃ s0 : V, s0 ∈ S := Finset.card_pos.mp (by omega)
    have hreach_S : ∀ x y : V, Gq.Reachable x y ↔ (x = y ∨ (x ∈ S ∧ y ∈ S)) := by
      intro x y
      constructor
      · intro hr
        obtain ⟨p⟩ := hr
        cases p with
        | nil => exact Or.inl rfl
        | @cons a b d hadj rest =>
          have hlast : ∀ {u w : V} (r : Gq.Walk u w), u ∈ S → w ∈ S := by
            intro u w r hu
            induction r with
            | nil => exact hu
            | cons h2 _ ih => exact ih h2.2.2
          exact Or.inr ⟨hadj.2.1, hlast rest hadj.2.2⟩
      · rintro (rfl | ⟨hx, hy⟩)
        · exact SimpleGraph.Reachable.refl _
        · obtain ⟨p⟩ := hSconn ⟨x, hx⟩ ⟨y, hy⟩
          refine ⟨p.map ⟨Subtype.val, ?_⟩⟩
          intro ⟨a, ha⟩ ⟨b, hb⟩ hab
          exact ⟨hab, ha, hb⟩
    let c0 := Gq.connectedComponentMk s0
    have hfiber_c0 : (Finset.univ.filter fun x : V => Gq.connectedComponentMk x = c0) = S := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c0, SimpleGraph.ConnectedComponent.eq,
        hreach_S]
      constructor
      · rintro (rfl | ⟨hx, _⟩) <;> assumption
      · intro hx; exact Or.inr ⟨hx, hs0⟩
    have hfiber_other : ∀ c : Gq.ConnectedComponent, c ≠ c0 →
        (Finset.univ.filter fun x : V => Gq.connectedComponentMk x = c).card = 1 := by
      intro c hc
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ w =>
        have hw_not : w ∉ S := by
          intro hwS
          exact hc (SimpleGraph.ConnectedComponent.eq.mpr ((hreach_S w s0).mpr (Or.inr ⟨hwS, hs0⟩)))
        have hsing : (Finset.univ.filter fun x : V => Gq.connectedComponentMk x = Gq.connectedComponentMk w) = {w} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            SimpleGraph.ConnectedComponent.eq, hreach_S]
          constructor
          · rintro (rfl | ⟨_, hwS⟩)
            · rfl
            · exact (hw_not hwS).elim
          · rintro rfl; exact Or.inl rfl
        rw [hsing, Finset.card_singleton]
    have hsum_cc : ∑ c : Gq.ConnectedComponent,
        ((Finset.univ.filter fun x : V => Gq.connectedComponentMk x = c).card - 1) = q := by
      rw [Finset.sum_eq_single c0]
      · rw [hfiber_c0, hScard]; omega
      · intro c _ hc; rw [hfiber_other c hc]; rfl
      · intro h; exact (h (Finset.mem_univ c0)).elim
    have hcomp_pos : ∀ c : Gq.ConnectedComponent,
        1 ≤ (Finset.univ.filter fun x : V => Gq.connectedComponentMk x = c).card := by
      intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ x => exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
    have hsum_card : ∑ c : Gq.ConnectedComponent,
        (Finset.univ.filter fun x : V => Gq.connectedComponentMk x = c).card = Fintype.card V := by
      have := Finset.card_eq_sum_card_fiberwise (f := Gq.connectedComponentMk)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa using this.symm
    have hcard_Gq : Gq.edgeFinset.card = q := by
      have h1 := acyclic_edge_card_eq_sum_comp_sub_one Gq hacyc_q
      have h2 : (∑ c : Gq.ConnectedComponent,
            ((Finset.univ.filter fun x : V => Gq.connectedComponentMk x = c).card - 1))
          + Fintype.card Gq.ConnectedComponent = Fintype.card V := by
        rw [← hsum_card]
        have hc : Fintype.card Gq.ConnectedComponent = ∑ _c : Gq.ConnectedComponent, 1 := by simp
        rw [hc, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hcomp_pos c)
      omega
    have hsum_choose : ∑ c : Gq.ConnectedComponent,
        (Nat.choose (Finset.univ.filter fun x : V => Gq.connectedComponentMk x = c).card 2 : ℝ)
        = (Nat.choose (q + 1) 2 : ℝ) := by
      rw [Finset.sum_eq_single c0]
      · rw [hfiber_c0, hScard]
      · intro c _ hc; rw [hfiber_other c hc]; simp
      · intro h; exact (h (Finset.mem_univ c0)).elim
    refine ⟨Gq, inferInstance, hGq_le, hcard_Gq, ?_⟩
    rw [hDinf_formula Gq hGq_le, hsum_choose]

end DemandPrior

end SelfHealing
