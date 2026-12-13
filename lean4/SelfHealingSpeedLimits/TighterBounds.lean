import SelfHealingSpeedLimits.PowerBounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Pure-Graph Tighter Lower Bounds on Network Self-Healing Speed Limits

Formalizes the cleared 6-block pure-graph portfolio from `research_tighter_bounds/audit.md`
strictly inside the pure-graph, zero-traffic model of `SelfHealingSpeedLimits`:
- **Block 1 (Path-LP Pillar A)**: Failed-edge-budget and cost-budget distance floors
  `budDistFloor`, `costDistFloor`, response/tail/universal envelopes, and concrete `Fin 4`
  serial-path strict separation (`N_LB^{2p,ex} = 1 < N_LB^{bud} = 3 = N_w^*`).
- **Block 2 (Path-LP Pillars B & C)**: Simple-path fractional `r`-cut inequality,
  exact finite cell linearization, zero-LP cost-split cell-knapsack bound, `sInf`-free
  Master Dual Speed Limits (both `γ = 0` arbitrary subsets and `γ ≥ 0` pre-target prefix
  schedules, budget-gated dual, and universal profile-synthesizing dual), universal
  domination over `heterogeneous_knapsack_bound`, and concrete `Fin 6` 2-corridor strict
  separation (`N_LB^{2p,ex} = 2`, `N_LB^{bud} = 2`, explicit dual certifies `|S| ≥ 4 = N_w^*`).
- **Block 3 (Combinatorial Direction A)**: No-double-count disjoint-role two-phase budgets
  `B^{match,int} ≤ B^{match,2pt} ≤ twoPhaseBudget`, heterogeneous-cost two-phase 3-scalar
  dual certificate `D(μ, λ, ν)` & primal domination over `heterogeneous_knapsack_bound`,
  and concrete `Fin 6` Twin-Star strict separation (unit-cost and heterogeneous-cost).
- **Block 4 (Combinatorial Direction B)**: General initial-component merge convexity
  (`general_merge_convexity_prod`), generalizing `thm:tree_tight` to arbitrary disconnected `G_0`.
- **Block 5 (Combinatorial Direction C)**: Contraction-forest invariant (component equivalence,
  acyclicity, parallel-class rank cut) and reconnection-gated shortcut bound `r_min^{sh}(e) ≤ r`.
- **Block 6 (Combinatorial Direction D)**: Component-diameter shortest-path cap,
  exact local-interval shortcut ceiling `sharpShCeiling ≤ polyShCeiling`, forbidden parallel-class
  bipartite reconnection ceiling `bipRecCeiling ≤ polyRecCeiling`, and fixed-radius step-profile
  universal bound.
-/

namespace SelfHealing

open Finset BigOperators SimpleGraph

namespace DemandPrior

variable {V : Type*} [DecidableEq V]

/-! ============================================================================
    BLOCK 1: Path-LP Pillar A — Budget & Cost Distance Floors + Serial Separation
    ============================================================================ -/

section Block1_BudgetFloors

/-- Number of edges of `F` traversed by walk `p` (with multiplicity). -/
def walkFailedCount {G : SimpleGraph V} (F : Finset (Sym2 V)) :
    ∀ {x y : V}, G.Walk x y → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => (if s(u, v) ∈ F then 1 else 0) + walkFailedCount F p

/-- Total `w`-weight of edges of `F` traversed by walk `p` (with multiplicity). -/
def walkFailedCost {G : SimpleGraph V} (w : Sym2 V → ℝ) (F : Finset (Sym2 V)) :
    ∀ {x y : V}, G.Walk x y → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => (if s(u, v) ∈ F then w s(u, v) else 0) + walkFailedCost w F p

lemma walkFailedCount_append {G : SimpleGraph V} (F : Finset (Sym2 V))
    {x y z : V} (p : G.Walk x y) (q : G.Walk y z) :
    walkFailedCount F (p.append q) = walkFailedCount F p + walkFailedCount F q := by
  induction p with
  | nil => simp [walkFailedCount]
  | cons h p ih =>
    simp only [SimpleGraph.Walk.cons_append, walkFailedCount, ih]
    omega

lemma walkFailedCount_reverse {G : SimpleGraph V} (F : Finset (Sym2 V))
    {x y : V} (p : G.Walk x y) :
    walkFailedCount F p.reverse = walkFailedCount F p := by
  induction p with
  | nil => rfl
  | @cons u v z h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkFailedCount_append, ih]
    simp only [walkFailedCount, add_zero, Sym2.eq_swap]
    omega

lemma walkFailedCost_append {G : SimpleGraph V} (w : Sym2 V → ℝ) (F : Finset (Sym2 V))
    {x y z : V} (p : G.Walk x y) (q : G.Walk y z) :
    walkFailedCost w F (p.append q) = walkFailedCost w F p + walkFailedCost w F q := by
  induction p with
  | nil => simp [walkFailedCost]
  | cons h p ih =>
    simp only [SimpleGraph.Walk.cons_append, walkFailedCost, ih]
    ring

lemma walkFailedCost_reverse {G : SimpleGraph V} (w : Sym2 V → ℝ) (F : Finset (Sym2 V))
    {x y : V} (p : G.Walk x y) :
    walkFailedCost w F p.reverse = walkFailedCost w F p := by
  induction p with
  | nil => rfl
  | @cons u v z h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkFailedCost_append, ih]
    simp only [walkFailedCost, add_zero, Sym2.eq_swap]
    ring

lemma walkFailedCount_mapLe {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (F : Finset (Sym2 V))
    {x y : V} (p : G₁.Walk x y) :
    walkFailedCount F (p.mapLe hle) = walkFailedCount F p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, walkFailedCount, ih]
    rfl

lemma walkFailedCost_mapLe {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (w : Sym2 V → ℝ) (F : Finset (Sym2 V)) {x y : V} (p : G₁.Walk x y) :
    walkFailedCost w F (p.mapLe hle) = walkFailedCost w F p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, walkFailedCost, ih]
    rfl

lemma walkFailedCount_eq_countP {G : SimpleGraph V} (F : Finset (Sym2 V))
    {x y : V} (p : G.Walk x y) :
    walkFailedCount F p = p.edges.countP (fun e => decide (e ∈ F)) := by
  induction p with
  | nil => simp [walkFailedCount]
  | @cons u v z h p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.countP_cons, walkFailedCount, ih]
    by_cases hm : s(u, v) ∈ F <;> simp [hm, add_comm]

lemma walkFailedCount_eq_card_toFinset_of_nodup {G : SimpleGraph V} (F : Finset (Sym2 V))
    {x y : V} (p : G.Walk x y) (hnodup : p.edges.Nodup) :
    walkFailedCount F p = (p.edges.toFinset.filter (fun e => e ∈ F)).card := by
  induction p with
  | nil => simp [walkFailedCount]
  | @cons u v z h p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have ih' := ih hnodup.2
    simp only [walkFailedCount, ih', SimpleGraph.Walk.edges_cons, List.toFinset_cons,
      Finset.filter_insert]
    have hnot : s(u, v) ∉ p.edges.toFinset := by
      simp [hnodup.1]
    by_cases hm : s(u, v) ∈ F
    · rw [if_pos hm, if_pos hm, Finset.card_insert_of_notMem]
      · omega
      · intro hmem; exact hnot (Finset.mem_filter.mp hmem).1
    · rw [if_neg hm, if_neg hm, zero_add]

lemma walkFailedCost_eq_sum_toFinset_of_nodup {G : SimpleGraph V} (w : Sym2 V → ℝ)
    (F : Finset (Sym2 V)) {x y : V} (p : G.Walk x y) (hnodup : p.edges.Nodup) :
    walkFailedCost w F p = ∑ e ∈ p.edges.toFinset.filter (fun e => e ∈ F), w e := by
  induction p with
  | nil => simp [walkFailedCost]
  | @cons u v z h p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have ih' := ih hnodup.2
    simp only [walkFailedCost, ih', SimpleGraph.Walk.edges_cons, List.toFinset_cons,
      Finset.filter_insert]
    have hnot : s(u, v) ∉ p.edges.toFinset := by
      simp [hnodup.1]
    by_cases hm : s(u, v) ∈ F
    · rw [if_pos hm, if_pos hm, Finset.sum_insert]
      intro hmem; exact hnot (Finset.mem_filter.mp hmem).1
    · rw [if_neg hm, if_neg hm, zero_add]

lemma walkFailedCost_nonneg {G : SimpleGraph V} {w : Sym2 V → ℝ} {F : Finset (Sym2 V)}
    (hw_nn : ∀ e ∈ F, 0 ≤ w e) {x y : V} (p : G.Walk x y) :
    0 ≤ walkFailedCost w F p := by
  induction p with
  | nil => exact le_rfl
  | @cons u v z h p ih =>
    unfold walkFailedCost
    split_ifs with hm
    · exact add_nonneg (hw_nn _ hm) ih
    · linarith

/-- Every edge of a walk in `addEdges G0 S` that lies in `F` (where `F` is disjoint from `G0`)
must belong to `S`. -/
lemma walk_edges_filter_subset_of_addEdges
    {G0 : SimpleGraph V} {F S : Finset (Sym2 V)}
    (hdisj : ∀ u v, G0.Adj u v → s(u, v) ∉ F)
    {x y : V} (p : (addEdges G0 (S : Set (Sym2 V))).Walk x y) :
    p.edges.toFinset.filter (fun e => e ∈ F) ⊆ S := by
  intro e he
  rcases Finset.mem_filter.mp he with ⟨he_p, heF⟩
  have he_list : e ∈ p.edges := List.mem_toFinset.mp he_p
  have hadj : e ∈ (addEdges G0 (S : Set (Sym2 V))).edgeSet := p.edges_subset_edgeSet he_list
  induction e using Sym2.ind with
  | _ u v =>
    have hG : (addEdges G0 (S : Set (Sym2 V))).Adj u v := hadj
    rcases hG with h0 | hS
    · exact False.elim (hdisj u v h0 heF)
    · exact hS.1

/-- Lifting a shortest simple path from `addEdges G0 S` into `GH`:
yields a simple path `p` in `GH` of exact length `(addEdges G0 S).edist x y` whose failed-edge
count is `≤ S.card` and whose failed-edge cost is `≤ ∑ e ∈ S, w e`. -/
lemma exists_simple_path_of_addEdges
    {GH G0 : SimpleGraph V} {F S : Finset (Sym2 V)}
    (hG0H : G0 ≤ GH)
    (hSH : ∀ e ∈ S, e ∈ GH.edgeSet)
    (hdisj : ∀ u v, G0.Adj u v → s(u, v) ∉ F)
    {x y : V} (hfin : (addEdges G0 (S : Set (Sym2 V))).edist x y < ⊤) :
    ∃ (p : GH.Walk x y), p.IsPath ∧
      (p.length : ℕ∞) = (addEdges G0 (S : Set (Sym2 V))).edist x y ∧
      walkFailedCount F p ≤ S.card ∧
      ∀ (w : Sym2 V → ℝ), (∀ e ∈ S, 0 ≤ w e) → walkFailedCost w F p ≤ ∑ e ∈ S, w e := by
  set GS := addEdges G0 (S : Set (Sym2 V))
  have hGS_le_GH : GS ≤ GH := by
    refine sup_le hG0H ?_
    intro a b hab
    exact hSH s(a, b) hab.1
  have hreach : GS.Reachable x y :=
    SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt hfin)
  obtain ⟨p0, hp0⟩ := hreach.exists_walk_length_eq_edist
  let p1 := p0.bypass
  have hp1_isPath : p1.IsPath := SimpleGraph.Walk.bypass_isPath p0
  have hp1_le : p1.length ≤ p0.length := SimpleGraph.Walk.length_bypass_le p0
  have hp1_ge : GS.edist x y ≤ (p1.length : ℕ∞) := SimpleGraph.edist_le p1
  have hp1_eq : (p1.length : ℕ∞) = GS.edist x y := by
    apply le_antisymm _ hp1_ge
    rw [← hp0]
    exact ENat.natCast_le_natCast.mpr hp1_le
  have hnodup : p1.edges.Nodup := hp1_isPath.isTrail.edges_nodup
  have hsub : p1.edges.toFinset.filter (fun e => e ∈ F) ⊆ S :=
    walk_edges_filter_subset_of_addEdges hdisj p1
  refine ⟨p1.mapLe hGS_le_GH, hp1_isPath.mapLe hGS_le_GH, ?_, ?_, ?_⟩
  · simpa [SimpleGraph.Walk.mapLe] using hp1_eq
  · rw [walkFailedCount_mapLe, walkFailedCount_eq_card_toFinset_of_nodup F p1 hnodup]
    exact Finset.card_le_card hsub
  · intro w hw_nn
    rw [walkFailedCost_mapLe, walkFailedCost_eq_sum_toFinset_of_nodup w F p1 hnodup]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ => hw_nn e he

/-- Vertex-level failed-edge-budget distance floor `h^{\rm bud}_{x,y}(q) ∈ ℕ∞`. -/
noncomputable def budDistFloorVert (GH : SimpleGraph V) (F : Finset (Sym2 V)) (q : ℕ)
    (x y : V) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ (p : GH.Walk x y), p.IsPath ∧ walkFailedCount F p ≤ q ∧ (p.length : ℕ∞) = d }

lemma budDistFloorVert_comm (GH : SimpleGraph V) (F : Finset (Sym2 V)) (q : ℕ) (x y : V) :
    budDistFloorVert GH F q x y = budDistFloorVert GH F q y x := by
  unfold budDistFloorVert
  congr 1
  ext d
  constructor
  · rintro ⟨p, hp, hcnt, hlen⟩
    exact ⟨p.reverse, hp.reverse, by rwa [walkFailedCount_reverse], by simpa using hlen⟩
  · rintro ⟨p, hp, hcnt, hlen⟩
    exact ⟨p.reverse, hp.reverse, by rwa [walkFailedCount_reverse], by simpa using hlen⟩

/-- Pair-level failed-edge-budget distance floor `h_k^{\rm bud}(q) ∈ ℕ∞` (Definition A.1). -/
noncomputable def budDistFloor (GH : SimpleGraph V) (F : Finset (Sym2 V)) (q : ℕ)
    (k : Sym2 V) : ℕ∞ :=
  Sym2.lift ⟨budDistFloorVert GH F q, budDistFloorVert_comm GH F q⟩ k

@[simp] lemma budDistFloor_mk (GH : SimpleGraph V) (F : Finset (Sym2 V)) (q : ℕ) (x y : V) :
    budDistFloor GH F q s(x, y) = budDistFloorVert GH F q x y := rfl

/-- Vertex-level cost-budget distance floor `h^{\rm cost}_{x,y}(T) ∈ ℕ∞`. -/
noncomputable def costDistFloorVert (GH : SimpleGraph V) (F : Finset (Sym2 V))
    (c : Sym2 V → ℝ) (T : ℝ) (x y : V) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ (p : GH.Walk x y), p.IsPath ∧ walkFailedCost c F p ≤ T ∧ (p.length : ℕ∞) = d }

lemma costDistFloorVert_comm (GH : SimpleGraph V) (F : Finset (Sym2 V))
    (c : Sym2 V → ℝ) (T : ℝ) (x y : V) :
    costDistFloorVert GH F c T x y = costDistFloorVert GH F c T y x := by
  unfold costDistFloorVert
  congr 1
  ext d
  constructor
  · rintro ⟨p, hp, hcost, hlen⟩
    exact ⟨p.reverse, hp.reverse, by rwa [walkFailedCost_reverse], by simpa using hlen⟩
  · rintro ⟨p, hp, hcost, hlen⟩
    exact ⟨p.reverse, hp.reverse, by rwa [walkFailedCost_reverse], by simpa using hlen⟩

/-- Pair-level cost-budget distance floor `h_k^{\rm cost}(T) ∈ ℕ∞` (Definition A.1). -/
noncomputable def costDistFloor (GH : SimpleGraph V) (F : Finset (Sym2 V))
    (c : Sym2 V → ℝ) (T : ℝ) (k : Sym2 V) : ℕ∞ :=
  Sym2.lift ⟨costDistFloorVert GH F c T, costDistFloorVert_comm GH F c T⟩ k

@[simp] lemma costDistFloor_mk (GH : SimpleGraph V) (F : Finset (Sym2 V))
    (c : Sym2 V → ℝ) (T : ℝ) (x y : V) :
    costDistFloor GH F c T s(x, y) = costDistFloorVert GH F c T x y := rfl

/-- **Lemma A.2 (Unit-Budget Floor Soundness)**:
For every `S ⊆ F` with `|S| ≤ q`, `h_k^{bud}(q) ≤ h_{G_0 + S}(k)`. -/
theorem budDistFloor_le_edist
    {GH G0 : SimpleGraph V} {F S : Finset (Sym2 V)} {q : ℕ}
    (hG0H : G0 ≤ GH)
    (hSH : ∀ e ∈ S, e ∈ GH.edgeSet)
    (hdisj : ∀ u v, G0.Adj u v → s(u, v) ∉ F)
    (hcard : S.card ≤ q) (k : Sym2 V) :
    budDistFloor GH F q k ≤ pairDist (addEdges G0 (S : Set (Sym2 V))) k := by
  induction k using Sym2.ind with
  | _ x y =>
    simp only [budDistFloor_mk, pairDist_mk]
    by_cases htop : (addEdges G0 (S : Set (Sym2 V))).edist x y = ⊤
    · rw [htop]; exact le_top
    · have hfin : (addEdges G0 (S : Set (Sym2 V))).edist x y < ⊤ := lt_top_iff_ne_top.mpr htop
      obtain ⟨p, hp, hlen, hcnt, _⟩ := exists_simple_path_of_addEdges hG0H hSH hdisj hfin
      exact sInf_le ⟨p, hp, le_trans hcnt hcard, hlen⟩

/-- **Lemma A.2 (Cost-Budget Floor Soundness)**:
For every `S ⊆ F` with `∑_{e ∈ S} c(e) ≤ T`, `h_k^{cost}(T) ≤ h_{G_0 + S}(k)`. -/
theorem costDistFloor_le_edist
    {GH G0 : SimpleGraph V} {F S : Finset (Sym2 V)} {c : Sym2 V → ℝ} {T : ℝ}
    (hG0H : G0 ≤ GH)
    (hSH : ∀ e ∈ S, e ∈ GH.edgeSet)
    (hdisj : ∀ u v, G0.Adj u v → s(u, v) ∉ F)
    (hc_nn : ∀ e ∈ S, 0 ≤ c e)
    (hcost : ∑ e ∈ S, c e ≤ T) (k : Sym2 V) :
    costDistFloor GH F c T k ≤ pairDist (addEdges G0 (S : Set (Sym2 V))) k := by
  induction k using Sym2.ind with
  | _ x y =>
    simp only [costDistFloor_mk, pairDist_mk]
    by_cases htop : (addEdges G0 (S : Set (Sym2 V))).edist x y = ⊤
    · rw [htop]; exact le_top
    · have hfin : (addEdges G0 (S : Set (Sym2 V))).edist x y < ⊤ := lt_top_iff_ne_top.mpr htop
      obtain ⟨p, hp, hlen, _, hfc⟩ := exists_simple_path_of_addEdges hG0H hSH hdisj hfin
      exact sInf_le ⟨p, hp, le_trans (hfc c hc_nn) hcost, hlen⟩

/-- Budget response upper envelope `Ā_w^{bud}(q) = ∑_{k ∈ Ω} π_k w(h_k^{bud}(q))`. -/
noncomputable def budUpperEnvelope (P : DemandPrior V) (GH : SimpleGraph V) (F : Finset (Sym2 V))
    (w : ℝ → ℝ) (q : ℕ) : ℝ :=
  ∑ k ∈ P.Ω, P.π k * evalExt w (budDistFloor GH F q k)

/-- Cost-budget response upper envelope `Ā_w^{cost}(T) = ∑_{k ∈ Ω} π_k w(h_k^{cost}(T))`. -/
noncomputable def costUpperEnvelope (P : DemandPrior V) (GH : SimpleGraph V) (F : Finset (Sym2 V))
    (c : Sym2 V → ℝ) (w : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ k ∈ P.Ω, P.π k * evalExt w (costDistFloor GH F c T k)

/-- Budget distance-tail lower envelope `τ̲^{bud}(q; r) = ∑_{k ∈ Ω} π_k 1{h_k^{bud}(q) > r}`. -/
noncomputable def budTailLower (P : DemandPrior V) (GH : SimpleGraph V) (F : Finset (Sym2 V))
    (q : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ P.Ω, if ltENat r (budDistFloor GH F q k) then P.π k else 0

/-- Budget universal deficit lower bound `D̲_∞^{bud}(q) = sup_r [τ̲^{bud}(q; r) - τ_{G^H}(r)]`. -/
noncomputable def budUnivDeficitLower (P : DemandPrior V) (GH : SimpleGraph V) (F : Finset (Sym2 V))
    (q : ℕ) : ℝ :=
  sSup (Set.range (fun r : ℝ => P.budTailLower GH F q r - P.tail GH r))

/-- **Theorem A.3 (Unit-Budget Upper Envelope Soundness)**:
For every `S ⊆ F` with `|S| ≤ q`, `A_w(G_0 + S) ≤ Ā_w^{bud}(q)`. -/
theorem aggResponse_le_budUpper (P : DemandPrior V)
    {GH G0 : SimpleGraph V} {F S : Finset (Sym2 V)} {q : ℕ} {w : ℝ → ℝ}
    (hw_anti : Antitone (fun m : ℕ => w (m : ℝ)))
    (hw_nn : ∀ m : ℕ, 0 ≤ w (m : ℝ))
    (hG0H : G0 ≤ GH)
    (hSH : ∀ e ∈ S, e ∈ GH.edgeSet)
    (hdisj : ∀ u v, G0.Adj u v → s(u, v) ∉ F)
    (hcard : S.card ≤ q) :
    P.aggResponse (addEdges G0 (S : Set (Sym2 V))) w ≤ P.budUpperEnvelope GH F w q := by
  unfold aggResponse budUpperEnvelope
  refine Finset.sum_le_sum fun k hk => ?_
  have hd := budDistFloor_le_edist hG0H hSH hdisj hcard k
  have hw_le : evalExt w (pairDist (addEdges G0 (S : Set (Sym2 V))) k)
      ≤ evalExt w (budDistFloor GH F q k) := by
    cases h1 : budDistFloor GH F q k with
    | top =>
      rw [h1] at hd
      rw [top_unique hd]
    | coe m =>
      rw [h1] at hd
      cases h2 : pairDist (addEdges G0 (S : Set (Sym2 V))) k with
      | top => simp [hw_nn m]
      | coe n =>
        rw [h2] at hd
        exact hw_anti (ENat.natCast_le_natCast.mp hd)
  exact mul_le_mul_of_nonneg_left hw_le (P.π_nonneg hk)

/-- **Theorem A.3 (Cost-Budget Upper Envelope Soundness)**:
For every `S ⊆ F` with `∑_{e ∈ S} c(e) ≤ T`, `A_w(G_0 + S) ≤ Ā_w^{cost}(T)`. -/
theorem aggResponse_le_costUpper (P : DemandPrior V)
    {GH G0 : SimpleGraph V} {F S : Finset (Sym2 V)} {c : Sym2 V → ℝ} {T : ℝ} {w : ℝ → ℝ}
    (hw_anti : Antitone (fun m : ℕ => w (m : ℝ)))
    (hw_nn : ∀ m : ℕ, 0 ≤ w (m : ℝ))
    (hG0H : G0 ≤ GH)
    (hSH : ∀ e ∈ S, e ∈ GH.edgeSet)
    (hdisj : ∀ u v, G0.Adj u v → s(u, v) ∉ F)
    (hc_nn : ∀ e ∈ S, 0 ≤ c e)
    (hcost : ∑ e ∈ S, c e ≤ T) :
    P.aggResponse (addEdges G0 (S : Set (Sym2 V))) w ≤ P.costUpperEnvelope GH F c w T := by
  unfold aggResponse costUpperEnvelope
  refine Finset.sum_le_sum fun k hk => ?_
  have hd := costDistFloor_le_edist hG0H hSH hdisj hc_nn hcost k
  have hw_le : evalExt w (pairDist (addEdges G0 (S : Set (Sym2 V))) k)
      ≤ evalExt w (costDistFloor GH F c T k) := by
    cases h1 : costDistFloor GH F c T k with
    | top =>
      rw [h1] at hd
      rw [top_unique hd]
    | coe m =>
      rw [h1] at hd
      cases h2 : pairDist (addEdges G0 (S : Set (Sym2 V))) k with
      | top => simp [hw_nn m]
      | coe n =>
        rw [h2] at hd
        exact hw_anti (ENat.natCast_le_natCast.mp hd)
  exact mul_le_mul_of_nonneg_left hw_le (P.π_nonneg hk)

/-- **Theorem A.3 (Distance-Tail & Universal Deficit Lower Envelopes)**:
For every `S ⊆ F` with `|S| ≤ q`, `τ̲^{bud}(q; r) ≤ τ_{G_0+S}(r)` for all `r`, and
`D̲_∞^{bud}(q) ≤ D_∞(G_0 + S)`. -/
theorem tail_budLower_le (P : DemandPrior V)
    {GH G0 : SimpleGraph V} {F S : Finset (Sym2 V)} {q : ℕ}
    (hG0H : G0 ≤ GH)
    (hSH : ∀ e ∈ S, e ∈ GH.edgeSet)
    (hdisj : ∀ u v, G0.Adj u v → s(u, v) ∉ F)
    (hcard : S.card ≤ q) (r : ℝ) :
    P.budTailLower GH F q r ≤ P.tail (addEdges G0 (S : Set (Sym2 V))) r := by
  unfold budTailLower tail
  refine Finset.sum_le_sum fun k hk => ?_
  have hd := budDistFloor_le_edist hG0H hSH hdisj hcard k
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 (ltENat_mono hd h1))
  · exact P.π_nonneg hk
  · exact le_rfl

theorem univDeficit_budLower_le (P : DemandPrior V)
    {GH G0 : SimpleGraph V} {F S : Finset (Sym2 V)} {q : ℕ}
    (hG0H : G0 ≤ GH)
    (hSH : ∀ e ∈ S, e ∈ GH.edgeSet)
    (hdisj : ∀ u v, G0.Adj u v → s(u, v) ∉ F)
    (hcard : S.card ≤ q) :
    P.budUnivDeficitLower GH F q ≤ P.univDeficit GH (addEdges G0 (S : Set (Sym2 V))) := by
  unfold budUnivDeficitLower univDeficit tailDeficit
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨r, rfl⟩
  have hle_r : P.budTailLower GH F q r - P.tail GH r
      ≤ P.tail (addEdges G0 (S : Set (Sym2 V))) r - P.tail GH r := by
    linarith [P.tail_budLower_le hG0H hSH hdisj hcard r]
  exact le_trans hle_r (le_csSup P.tail_diff_bddAbove ⟨r, rfl⟩)

/-! #### Strict Separation 1: `Fin 4` Serial Path `P_4` (`N_LB^{2p,ex} = 1 < N_LB^{bud} = 3 = N_w^*`) -/

section Separation1_SerialP4

/-- Healthy 4-vertex path `0 - 1 - 2 - 3`. -/
def P4_GH : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)}

/-- All 3 edges failed. -/
def P4_F : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3)}

/-- Single communicating pair `{0, 3}` with prior `π = 1`. -/
def P4_prior : DemandPrior (Fin 4) where
  Ω := {s(0, 3)}
  hΩ_nonempty := Finset.singleton_nonempty _
  hΩ_nondiag := by intro k hk; simp only [Finset.mem_singleton] at hk; subst hk; decide
  π := fun _ => 1
  hπ_pos := fun _ _ => zero_lt_one
  hπ_sum := by simp

lemma P4_adj_iff (a b : Fin 4) :
    P4_GH.Adj a b ↔ (s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3)) ∧ a ≠ b := by
  simp [P4_GH, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]

lemma P4_walk_failedCount_eq_length {x y : Fin 4} (p : P4_GH.Walk x y) :
    walkFailedCount P4_F p = p.length := by
  induction p with
  | nil => rfl
  | @cons u v z h p ih =>
    have hmem : s(u, v) ∈ P4_F := by
      have h' := (P4_adj_iff u v).mp h
      simp only [P4_F, Finset.mem_insert, Finset.mem_singleton]
      exact h'.1
    simp only [walkFailedCount, if_pos hmem, SimpleGraph.Walk.length_cons, ih]
    omega

lemma P4_walk_length_ge_three (p : P4_GH.Walk (0 : Fin 4) (3 : Fin 4)) : 3 ≤ p.length := by
  have hstep : ∀ (a b : Fin 4), P4_GH.Adj a b → (b.val : ℤ) - (a.val : ℤ) ≤ 1 := by
    intro a b hab
    rw [P4_adj_iff] at hab
    revert a b hab; decide
  have hdiff : ∀ {x y : Fin 4} (q : P4_GH.Walk x y), (y.val : ℤ) - (x.val : ℤ) ≤ (q.length : ℤ) := by
    intro x y q
    induction q with
    | nil => simp
    | @cons a b c hab q ih =>
      have h1 := hstep a b hab
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  have h03 := hdiff p
  change ((3 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) ≤ (p.length : ℤ) at h03
  omega

/-- **Strict Separation 1 (`Fin 4` Serial Path `P_4`, Example A.1)**:
For ANY monotone profile `w` with `0 < w(3) ≤ 1` and full recovery target `A_tar = w(3)`:
1. Every edge `e ∈ P4_F` achieves exact single-step reconnection gain `w(3) = D_req` from `P4_GH - e`,
   so `twoPhaseBudget P4_F 4 (fun _ => w 3) (fun _ => 0) (w 3) 1 = w 3 ≥ D_req` (`N_LB^{2p,ex} = 1`).
2. Yet `budDistFloor P4_GH P4_F 2 s(0, 3) = ⊤`, so `budUpperEnvelope P4_prior P4_GH P4_F w 2 = 0 < w 3`,
   certifying that NO subset `S ⊆ P4_F` of size `≤ 2` can reach `A_tar` (`N_LB^{bud} = 3 = N_w^*`)! -/
theorem separation1_serial_P4 {w : ℝ → ℝ} (hw3_pos : 0 < w 3) :
    twoPhaseBudget P4_F 4 (fun _ => w 3) (fun _ => 0) (w 3) 1 = w 3 ∧
    budDistFloor P4_GH P4_F 2 s(0, 3) = ⊤ ∧
    P4_prior.budUpperEnvelope P4_GH P4_F w 2 < w 3 := by
  have hbud_top : budDistFloor P4_GH P4_F 2 s(0, 3) = ⊤ := by
    simp only [budDistFloor_mk, budDistFloorVert]
    have hempty : { d : ℕ∞ | ∃ p : P4_GH.Walk 0 3, p.IsPath ∧ walkFailedCount P4_F p ≤ 2 ∧
        (p.length : ℕ∞) = d } = ∅ := by
      ext d
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro p _ hcnt _
      rw [P4_walk_failedCount_eq_length] at hcnt
      have hge := P4_walk_length_ge_three p
      omega
    rw [hempty, sInf_empty]
  have henv : P4_prior.budUpperEnvelope P4_GH P4_F w 2 = 0 := by
    unfold budUpperEnvelope P4_prior
    simp [hbud_top]
  have h2p : twoPhaseBudget P4_F 4 (fun _ => w 3) (fun _ => 0) (w 3) 1 = w 3 := by
    have htop1 : topKSum P4_F (fun _ => w 3) 1 = w 3 := by
      unfold topKSum
      have hne : (P4_F.powersetCard 1).Nonempty :=
        ⟨{s(0, 1)}, Finset.mem_powersetCard.mpr ⟨by simp [P4_F], by simp⟩⟩
      rw [dif_pos hne]
      apply le_antisymm
      · refine Finset.sup'_le hne _ fun S hS => ?_
        have hcard := (Finset.mem_powersetCard.mp hS).2
        simp [hcard]
      · exact le_trans (by simp : w 3 ≤ ∑ _e ∈ ({s(0, 1)} : Finset (Sym2 (Fin 4))), w 3)
          (Finset.le_sup' (fun S => ∑ _e ∈ S, w 3)
            (Finset.mem_powersetCard.mpr ⟨by simp [P4_F], by simp⟩))
    have htop0_rec : topKSum P4_F (fun _ => w 3) 0 = 0 := by
      unfold topKSum
      have hne : (P4_F.powersetCard 0).Nonempty := ⟨∅, by simp⟩
      rw [dif_pos hne]
      apply le_antisymm
      · refine Finset.sup'_le hne _ fun S hS => ?_
        have hcard := (Finset.mem_powersetCard.mp hS).2
        simp [Finset.card_eq_zero.mp hcard]
      · exact le_trans (by simp) (Finset.le_sup' (fun S => ∑ _e ∈ S, w 3) (b := ∅) (by simp))
    have htop0_sh : topKSum P4_F (fun _ => (0 : ℝ)) 0 = 0 := by
      unfold topKSum; split_ifs with hne
      · apply le_antisymm
        · exact Finset.sup'_le hne _ fun S _ => by simp
        · obtain ⟨S, hS⟩ := hne
          exact le_trans (by simp) (Finset.le_sup' (fun T => ∑ _e ∈ T, (0 : ℝ)) hS)
      · rfl
    have htop1_sh : topKSum P4_F (fun _ => (0 : ℝ)) 1 = 0 := by
      unfold topKSum; split_ifs with hne
      · apply le_antisymm
        · exact Finset.sup'_le hne _ fun S _ => by simp
        · obtain ⟨S, hS⟩ := hne
          exact le_trans (by simp) (Finset.le_sup' (fun T => ∑ _e ∈ T, (0 : ℝ)) hS)
      · rfl
    unfold twoPhaseBudget
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun r hr => ?_
      have hr2 : r = 0 ∨ r = 1 := by
        have hlt := Finset.mem_range.mp hr
        omega
      rcases hr2 with rfl | rfl
      · simp [htop0_rec, htop1_sh, le_of_lt hw3_pos]
      · simp [htop1, htop0_sh]
    · have h1 : (1 : ℕ) ∈ Finset.range (min 1 (4 - 1) + 1) := by decide
      have hle := Finset.le_sup' (fun r =>
        min (topKSum P4_F (fun _ => w 3) r) (w 3) + topKSum P4_F (fun _ => (0 : ℝ)) (1 - r)) h1
      simpa [htop1, htop0_sh] using hle
  exact ⟨h2p, hbud_top, by linarith⟩

end Separation1_SerialP4

end Block1_BudgetFloors

/-! ============================================================================
    BLOCK 2: Path-LP Pillars B & C — Fractional r-Cut, Cost-Split Knapsack,
             Master Dual Speed Limits, Knapsack Domination, & 2-Corridor Separation
    ============================================================================ -/

section Block2_PathLPDuals

/-- **Theorem B.3 (Fractional `r`-Cut Metric Inequality — `sInf`-free simple-path form)**:
If `d_lam ≤ walkFailedCost lam F p` for every simple `x–y` path `p` in `GH` of length `≤ r`,
then for every `S ⊆ F` with `S ⊆ GH.edgeSet`,
`d_lam * 1{h_{G_0+S}(x, y) ≤ r} ≤ ∑_{e ∈ S} lam(e)`. -/
theorem fractional_rcut_ineq
    {GH G0 : SimpleGraph V} {F S : Finset (Sym2 V)}
    {lam : Sym2 V → ℝ} {d_lam : ℝ} {r : ℕ} {x y : V}
    (hG0H : G0 ≤ GH)
    (hSH : ∀ e ∈ S, e ∈ GH.edgeSet)
    (hdisj : ∀ u v, G0.Adj u v → s(u, v) ∉ F)
    (hlam_nn : ∀ e ∈ S, 0 ≤ lam e)
    (hd_le : ∀ p : GH.Walk x y, p.IsPath → p.length ≤ r → d_lam ≤ walkFailedCost lam F p) :
    d_lam * (if pairDist (addEdges G0 (S : Set (Sym2 V))) s(x, y) ≤ (r : ℕ∞) then 1 else 0)
      ≤ ∑ e ∈ S, lam e := by
  split_ifs with hle
  · rw [mul_one]
    have hfin : (addEdges G0 (S : Set (Sym2 V))).edist x y < ⊤ :=
      lt_of_le_of_lt hle (ENat.natCast_lt_top r)
    obtain ⟨p, hp, hlen, _, hcost⟩ := exists_simple_path_of_addEdges hG0H hSH hdisj hfin
    have hplen : p.length ≤ r := by
      have : (p.length : ℕ∞) ≤ (r : ℕ∞) := by rwa [hlen]
      exact ENat.natCast_le_natCast.mp this
    exact le_trans (hd_le p hp hplen) (hcost lam hlam_nn)
  · rw [mul_zero]
    exact Finset.sum_nonneg hlam_nn

/-- **Theorem B.4 (Cost-Splitting Cell-Knapsack Lower Bound)**:
If cell metrics `lam : ι → Sym2 V → ℝ` sub-partition edge costs `∑_{i ∈ I} lam i e ≤ c e`
for every `e ∈ F` and each cell price satisfies `p_i * y_i ≤ ∑_{e ∈ S} lam i e`, then
`∑_{i ∈ I} p_i * y_i ≤ ∑_{e ∈ S} c e`. -/
theorem cost_split_cell_knapsack_bound
    {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {F S : Finset (Sym2 V)} (hSF : S ⊆ F)
    (c : Sym2 V → ℝ) (lam : ι → Sym2 V → ℝ) (p y : ι → ℝ)
    (hsplit : ∀ e ∈ F, ∑ i ∈ I, lam i e ≤ c e)
    (hcell : ∀ i ∈ I, p i * y i ≤ ∑ e ∈ S, lam i e) :
    ∑ i ∈ I, p i * y i ≤ ∑ e ∈ S, c e := by
  calc ∑ i ∈ I, p i * y i
      ≤ ∑ i ∈ I, ∑ e ∈ S, lam i e := Finset.sum_le_sum hcell
    _ = ∑ e ∈ S, ∑ i ∈ I, lam i e := Finset.sum_comm
    _ ≤ ∑ e ∈ S, c e := Finset.sum_le_sum fun e he => hsplit e (hSF he)

/-- Helper: exact finite-distance gain `evalExt w (pairDist (G_0+S) k) - evalExt w (pairDist G_0 k)`
bounded by the simple-path dual inequality on every `k ∈ P.Ω`. -/
lemma pair_gain_dual_bound
    (P : DemandPrior V) {GH G0 : SimpleGraph V} {F S : Finset (Sym2 V)}
    {w : ℝ → ℝ} {coef : ℝ}
    (lam : Sym2 V → Sym2 V → ℝ) (v : Sym2 V → ℝ)
    (hG0H : G0 ≤ GH)
    (hSH : ∀ e ∈ S, e ∈ GH.edgeSet)
    (hdisj : ∀ u v, G0.Adj u v → s(u, v) ∉ F)
    (hlam_nn : ∀ k ∈ P.Ω, ∀ e ∈ S, 0 ≤ lam k e)
    (hv_nn : ∀ k ∈ P.Ω, 0 ≤ v k)
    (hdual_path : ∀ k ∈ P.Ω, ∀ (x y : V), k = s(x, y) →
      ∀ (p : GH.Walk x y), p.IsPath → (p.length : ℕ∞) < pairDist G0 k →
        coef * P.π k * (w (p.length : ℝ) - evalExt w (pairDist G0 k))
          ≤ walkFailedCost (lam k) F p + v k) :
    coef * (P.aggResponse (addEdges G0 (S : Set (Sym2 V))) w - P.aggResponse G0 w)
      ≤ ∑ e ∈ S, (∑ k ∈ P.Ω, lam k e) + ∑ k ∈ P.Ω, v k := by
  set GS := addEdges G0 (S : Set (Sym2 V))
  have hG0_le_GS : G0 ≤ GS := le_addEdges G0 _
  have hlhs : coef * (P.aggResponse GS w - P.aggResponse G0 w)
      = ∑ k ∈ P.Ω, coef * P.π k * (evalExt w (pairDist GS k) - evalExt w (pairDist G0 k)) := by
    unfold aggResponse
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hlhs, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hd_le : pairDist GS k ≤ pairDist G0 k := by
    induction k using Sym2.ind with
    | _ x y => exact edist_anti_graph hG0_le_GS x y
  rcases eq_or_lt_of_le hd_le with heq | hlt
  · rw [heq, sub_self, mul_zero]
    exact add_nonneg (Finset.sum_nonneg fun e he => hlam_nn k hk e he) (hv_nn k hk)
  · induction k using Sym2.ind with
    | _ x y =>
      simp only [pairDist_mk] at hlt ⊢
      have hfin : GS.edist x y < ⊤ := lt_of_lt_of_le hlt le_top
      obtain ⟨p, hp, hlen, _, hcost⟩ := exists_simple_path_of_addEdges hG0H hSH hdisj hfin
      have hplen_lt : (p.length : ℕ∞) < pairDist G0 s(x, y) := by
        simpa [pairDist_mk, hlen] using hlt
      have hdp := hdual_path s(x, y) hk x y rfl p hp hplen_lt
      rw [pairDist_mk] at hdp
      have hfc := hcost (lam s(x, y)) (hlam_nn s(x, y) hk)
      rw [← hlen, evalExt_nat]
      linarith

/-- **Theorem C.1, Part 1 (`γ = 0`, arbitrary subsets `S ⊆ F`)**:
Master Certified Dual Speed Limit without single-edge restriction (valid even for batch repairs).
Zero LP duality / zero `sInf` needed! -/
theorem master_dual_speed_limit_subset
    (P : DemandPrior V) {GH G0 : SimpleGraph V} {F S : Finset (Sym2 V)}
    {w : ℝ → ℝ} {c : Sym2 V → ℝ} {A_tar μ : ℝ}
    (lam : Sym2 V → Sym2 V → ℝ) (v u : Sym2 V → ℝ)
    (hG0H : G0 ≤ GH)
    (hSF : S ⊆ F)
    (hFH : ∀ e ∈ F, e ∈ GH.edgeSet)
    (hdisj : ∀ a b, G0.Adj a b → s(a, b) ∉ F)
    (hμ_nn : 0 ≤ μ)
    (hlam_nn : ∀ k ∈ P.Ω, ∀ e ∈ F, 0 ≤ lam k e)
    (hv_nn : ∀ k ∈ P.Ω, 0 ≤ v k)
    (hu_nn : ∀ e ∈ F, 0 ≤ u e)
    (hdual_path : ∀ k ∈ P.Ω, ∀ (x y : V), k = s(x, y) →
      ∀ (p : GH.Walk x y), p.IsPath → (p.length : ℕ∞) < pairDist G0 k →
        μ * P.π k * (w (p.length : ℝ) - evalExt w (pairDist G0 k))
          ≤ walkFailedCost (lam k) F p + v k)
    (hdual_edge : ∀ e ∈ F, ∑ k ∈ P.Ω, lam k e - u e ≤ c e)
    (hreach : A_tar ≤ P.aggResponse (addEdges G0 (S : Set (Sym2 V))) w) :
    μ * (A_tar - P.aggResponse G0 w) - ∑ k ∈ P.Ω, v k - ∑ e ∈ F, u e
      ≤ ∑ e ∈ S, c e := by
  have h1 := P.pair_gain_dual_bound lam v hG0H (fun e he => hFH e (hSF he)) hdisj
    (fun k hk e he => hlam_nn k hk e (hSF he)) hv_nn hdual_path
  have h2 : ∑ e ∈ S, ∑ k ∈ P.Ω, lam k e ≤ ∑ e ∈ S, (c e + u e) :=
    Finset.sum_le_sum fun e he => by linarith [hdual_edge e (hSF he)]
  have h3 : ∑ e ∈ S, u e ≤ ∑ e ∈ F, u e :=
    Finset.sum_le_sum_of_subset_of_nonneg hSF fun e he _ => hu_nn e he
  have h4 : μ * (A_tar - P.aggResponse G0 w)
      ≤ μ * (P.aggResponse (addEdges G0 (S : Set (Sym2 V))) w - P.aggResponse G0 w) :=
    mul_le_mul_of_nonneg_left (by linarith) hμ_nn
  rw [Finset.sum_add_distrib] at h2
  linarith

/-- Helper: restoring distinct edges `e_0, ..., e_{m-1}` one by one starting from `G 0` produces
`G m = addEdges (G 0) (image edgeOf (range m))`. -/
lemma schedule_graph_eq_addEdges
    {q : ℕ} (G : ℕ → SimpleGraph V) (u_e v_e : ℕ → V)
    (hstep : ∀ ℓ < q, G (ℓ + 1) = addEdge (G ℓ) (u_e ℓ) (v_e ℓ))
    (m : ℕ) (hm : m ≤ q) :
    G m = addEdges (G 0) (((Finset.range m).image (fun ℓ => s(u_e ℓ, v_e ℓ)) : Finset (Sym2 V)) : Set (Sym2 V)) := by
  induction m with
  | zero =>
    ext a b
    simp [addEdges]
  | succ k ih =>
    have hk_lt : k < q := Nat.lt_of_succ_le hm
    rw [hstep k hk_lt, ih (Nat.le_of_lt hk_lt)]
    ext a b
    simp only [addEdge, addEdges, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ((h0 | ⟨⟨ℓ, hℓ, heq⟩, hne⟩) | ⟨heq, hne⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨⟨ℓ, Nat.lt_succ_of_lt hℓ, heq⟩, hne⟩
      · exact Or.inr ⟨⟨k, Nat.lt_succ_self k, heq.symm⟩, hne⟩
    · rintro (h0 | ⟨⟨ℓ, hℓ, heq⟩, hne⟩)
      · exact Or.inl (Or.inl h0)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with hlt | rfl
        · exact Or.inl (Or.inr ⟨⟨ℓ, hlt, heq⟩, hne⟩)
        · exact Or.inr ⟨heq.symm, hne⟩

/-- **Theorem C.1, Part 2 (`γ ≥ 0`, single-edge schedules with pre-target ceilings `Γhat`)**:
Passes to the first-hitting prefix `S' = {e_0, ..., e_{N_hit - 1}} ⊆ S` (all strictly pre-target)
so pre-target ceilings `Γhat` apply soundly even if the schedule continues past `A_tar`! -/
theorem master_dual_speed_limit_schedule
    (P : DemandPrior V) {GH : SimpleGraph V} {F : Finset (Sym2 V)} {q : ℕ}
    (G : ℕ → SimpleGraph V) (u_e v_e : ℕ → V)
    {w : ℝ → ℝ} {c Γhat : Sym2 V → ℝ} {A_tar μ γ : ℝ}
    (lam : Sym2 V → Sym2 V → ℝ) (v u : Sym2 V → ℝ)
    (hG0H : G 0 ≤ GH)
    (hFH : ∀ e ∈ F, e ∈ GH.edgeSet)
    (hdisj : ∀ a b, (G 0).Adj a b → s(a, b) ∉ F)
    (hstep : ∀ ℓ < q, G (ℓ + 1) = addEdge (G ℓ) (u_e ℓ) (v_e ℓ))
    (hmem_F : ∀ ℓ < q, s(u_e ℓ, v_e ℓ) ∈ F)
    (hinj : Set.InjOn (fun ℓ => s(u_e ℓ, v_e ℓ)) (Finset.range q : Set ℕ))
    (hc_nn : ∀ e ∈ F, 0 ≤ c e)
    (hμ_nn : 0 ≤ μ) (hγ_nn : 0 ≤ γ)
    (hlam_nn : ∀ k ∈ P.Ω, ∀ e ∈ F, 0 ≤ lam k e)
    (hv_nn : ∀ k ∈ P.Ω, 0 ≤ v k)
    (hu_nn : ∀ e ∈ F, 0 ≤ u e)
    (hpre_ceil : ∀ ℓ < q, P.aggResponse (G ℓ) w < A_tar →
      P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ Γhat s(u_e ℓ, v_e ℓ))
    (hdual_path : ∀ k ∈ P.Ω, ∀ (x y : V), k = s(x, y) →
      ∀ (p : GH.Walk x y), p.IsPath → (p.length : ℕ∞) < pairDist (G 0) k →
        (μ - γ) * P.π k * (w (p.length : ℝ) - evalExt w (pairDist (G 0) k))
          ≤ walkFailedCost (lam k) F p + v k)
    (hdual_edge : ∀ e ∈ F, ∑ k ∈ P.Ω, lam k e + γ * Γhat e - u e ≤ c e)
    (hreach : A_tar ≤ P.aggResponse (G q) w) :
    μ * (A_tar - P.aggResponse (G 0) w) - ∑ k ∈ P.Ω, v k - ∑ e ∈ F, u e
      ≤ ∑ ℓ ∈ Finset.range q, c s(u_e ℓ, v_e ℓ) := by
  classical
  -- Pass to the first-hitting index `N_hit = Nat.find ... ≤ q`.
  have hex : ∃ m : ℕ, m ≤ q ∧ A_tar ≤ P.aggResponse (G m) w := ⟨q, le_rfl, hreach⟩
  let N_hit := Nat.find hex
  have hN_spec : N_hit ≤ q ∧ A_tar ≤ P.aggResponse (G N_hit) w := Nat.find_spec hex
  have hpre : ∀ ℓ < N_hit, P.aggResponse (G ℓ) w < A_tar := by
    intro ℓ hℓ
    by_contra hge; push Not at hge
    exact Nat.find_min hex hℓ ⟨le_trans (le_of_lt hℓ) hN_spec.1, hge⟩
  let edgeOf : ℕ → Sym2 V := fun ℓ => s(u_e ℓ, v_e ℓ)
  let S' : Finset (Sym2 V) := (Finset.range N_hit).image edgeOf
  have hS'_sub_F : S' ⊆ F := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨ℓ, hℓ, rfl⟩
    exact hmem_F ℓ (lt_of_lt_of_le (Finset.mem_range.mp hℓ) hN_spec.1)
  have hGN_eq : G N_hit = addEdges (G 0) (S' : Set (Sym2 V)) :=
    schedule_graph_eq_addEdges G u_e v_e hstep N_hit hN_spec.1
  have hinj' : Set.InjOn edgeOf (Finset.range N_hit : Set ℕ) :=
    hinj.mono fun ℓ hℓ => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hℓ) hN_spec.1)
  -- Telescoping pre-target ceiling sum on `S'`:
  have hteles : P.aggResponse (G N_hit) w - P.aggResponse (G 0) w
      = ∑ ℓ ∈ Finset.range N_hit, P.repairGain (G ℓ) (G (ℓ + 1)) w := by
    have hgen : ∀ n : ℕ, P.aggResponse (G n) w - P.aggResponse (G 0) w
        = ∑ ℓ ∈ Finset.range n, P.repairGain (G ℓ) (G (ℓ + 1)) w := by
      intro n; induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; unfold repairGain; ring
    exact hgen N_hit
  have hgain_le_Γ : P.aggResponse (G N_hit) w - P.aggResponse (G 0) w ≤ ∑ e ∈ S', Γhat e := by
    rw [hteles, Finset.sum_image (fun a ha b hb h => hinj' ha hb h)]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hlt : ℓ < N_hit := Finset.mem_range.mp hℓ
    exact hpre_ceil ℓ (lt_of_lt_of_le hlt hN_spec.1) (hpre ℓ hlt)
  -- Apply `pair_gain_dual_bound` on `S'` with `coef = μ - γ`:
  have h1 := P.pair_gain_dual_bound (S := S') (coef := μ - γ) lam v hG0H
    (fun e he => hFH e (hS'_sub_F he)) hdisj
    (fun k hk e he => hlam_nn k hk e (hS'_sub_F he)) hv_nn hdual_path
  rw [← hGN_eq] at h1
  have hγ_mul : γ * (P.aggResponse (G N_hit) w - P.aggResponse (G 0) w)
      ≤ ∑ e ∈ S', γ * Γhat e := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hgain_le_Γ hγ_nn
  have hcomb : μ * (P.aggResponse (G N_hit) w - P.aggResponse (G 0) w)
      ≤ ∑ e ∈ S', (∑ k ∈ P.Ω, lam k e + γ * Γhat e) + ∑ k ∈ P.Ω, v k := by
    rw [Finset.sum_add_distrib]
    linarith
  have h2 : ∑ e ∈ S', (∑ k ∈ P.Ω, lam k e + γ * Γhat e) ≤ ∑ e ∈ S', c e + ∑ e ∈ S', u e := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e he => by linarith [hdual_edge e (hS'_sub_F he)]
  have h3 : ∑ e ∈ S', u e ≤ ∑ e ∈ F, u e :=
    Finset.sum_le_sum_of_subset_of_nonneg hS'_sub_F fun e he _ => hu_nn e he
  have h4 : μ * (A_tar - P.aggResponse (G 0) w)
      ≤ μ * (P.aggResponse (G N_hit) w - P.aggResponse (G 0) w) :=
    mul_le_mul_of_nonneg_left (by linarith [hN_spec.2]) hμ_nn
  have hcost_le : ∑ e ∈ S', c e ≤ ∑ ℓ ∈ Finset.range q, c (edgeOf ℓ) := by
    rw [Finset.sum_image (fun a ha b hb h => hinj' ha hb h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hN_spec.1) fun ℓ hℓ _ => hc_nn _ (hmem_F ℓ (Finset.mem_range.mp hℓ))
  linarith

/-- **Theorem C.2 (Budget-Gated Dual Certificate for `N_w^* ≥ q + 1`)**:
Path dual feasibility is required ONLY for lengths `≥ budDistFloor GH F q k`! -/
theorem budget_gated_dual_cert
    (P : DemandPrior V) {GH G0 : SimpleGraph V} {F S : Finset (Sym2 V)} {q : ℕ}
    {w : ℝ → ℝ} {η : ℝ}
    (lam : Sym2 V → Sym2 V → ℝ) (v u : Sym2 V → ℝ)
    (hG0H : G0 ≤ GH)
    (hSF : S ⊆ F)
    (hFH : ∀ e ∈ F, e ∈ GH.edgeSet)
    (hdisj : ∀ a b, G0.Adj a b → s(a, b) ∉ F)
    (hcard : S.card ≤ q)
    (hη_nn : 0 ≤ η)
    (hlam_nn : ∀ k ∈ P.Ω, ∀ e ∈ F, 0 ≤ lam k e)
    (hv_nn : ∀ k ∈ P.Ω, 0 ≤ v k)
    (hu_nn : ∀ e ∈ F, 0 ≤ u e)
    (hdual_path : ∀ k ∈ P.Ω, ∀ (x y : V), k = s(x, y) →
      ∀ (p : GH.Walk x y), p.IsPath →
        budDistFloor GH F q k ≤ (p.length : ℕ∞) →
        (p.length : ℕ∞) < pairDist G0 k →
        P.π k * (w (p.length : ℝ) - evalExt w (pairDist G0 k))
          ≤ walkFailedCost (lam k) F p + v k)
    (hdual_edge : ∀ e ∈ F, ∑ k ∈ P.Ω, lam k e ≤ η + u e) :
    P.aggResponse (addEdges G0 (S : Set (Sym2 V))) w - P.aggResponse G0 w
      ≤ η * (q : ℝ) + ∑ e ∈ F, u e + ∑ k ∈ P.Ω, v k := by
  set GS := addEdges G0 (S : Set (Sym2 V))
  have hG0_le_GS : G0 ≤ GS := le_addEdges G0 _
  have hstep1 : P.aggResponse GS w - P.aggResponse G0 w
      ≤ ∑ e ∈ S, (∑ k ∈ P.Ω, lam k e) + ∑ k ∈ P.Ω, v k := by
    have hlhs : P.aggResponse GS w - P.aggResponse G0 w
        = ∑ k ∈ P.Ω, P.π k * (evalExt w (pairDist GS k) - evalExt w (pairDist G0 k)) := by
      unfold aggResponse
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlhs, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hd_le : pairDist GS k ≤ pairDist G0 k := by
      induction k using Sym2.ind with
      | _ x y => exact edist_anti_graph hG0_le_GS x y
    rcases eq_or_lt_of_le hd_le with heq | hlt
    · rw [heq, sub_self, mul_zero]
      exact add_nonneg (Finset.sum_nonneg fun e he => hlam_nn k hk e (hSF he)) (hv_nn k hk)
    · induction k using Sym2.ind with
      | _ x y =>
        simp only [pairDist_mk] at hlt ⊢
        have hfin : GS.edist x y < ⊤ := lt_of_lt_of_le hlt le_top
        obtain ⟨p, hp, hlen, _, hcost⟩ :=
          exists_simple_path_of_addEdges hG0H (fun e he => hFH e (hSF he)) hdisj hfin
        have hbud : budDistFloor GH F q s(x, y) ≤ (p.length : ℕ∞) := by
          rw [hlen]
          exact budDistFloor_le_edist hG0H (fun e he => hFH e (hSF he)) hdisj hcard s(x, y)
        have hplen_lt : (p.length : ℕ∞) < pairDist G0 s(x, y) := by
          simpa [pairDist_mk, hlen] using hlt
        have hdp := hdual_path s(x, y) hk x y rfl p hp hbud hplen_lt
        rw [pairDist_mk] at hdp
        have hfc := hcost (lam s(x, y)) (fun e he => hlam_nn s(x, y) hk e (hSF he))
        rw [← hlen, evalExt_nat]
        linarith
  have h2 : ∑ e ∈ S, ∑ k ∈ P.Ω, lam k e ≤ ∑ e ∈ S, (η + u e) :=
    Finset.sum_le_sum fun e he => hdual_edge e (hSF he)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  have hcard_r : (S.card : ℝ) * η ≤ η * (q : ℝ) := by
    have hq : (S.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard
    nlinarith
  have h3 : ∑ e ∈ S, u e ≤ ∑ e ∈ F, u e :=
    Finset.sum_le_sum_of_subset_of_nonneg hSF fun e he _ => hu_nn e he
  linarith

/-- **Theorem C.3 (Universal Profile-Synthesizing Dual Speed Limit for `T_∞^*(ε)`)**:
Any nonnegative radius-multiplier kernel `μ : ℕ → ℝ` with path/edge dual feasibility certifies
a lower bound on `∑_{e ∈ S} c(e)` for EVERY `S ⊆ F` reaching `D_∞(G_0 + S) ≤ ε`. -/
theorem universal_dual_speed_limit
    [Fintype V] (P : DemandPrior V) {GH G0 : SimpleGraph V} {F S : Finset (Sym2 V)}
    {c : Sym2 V → ℝ} {ε : ℝ}
    (μ : ℕ → ℝ) (lam : Sym2 V → Sym2 V → ℝ) (v u : Sym2 V → ℝ)
    (hG0H : G0 ≤ GH)
    (hSF : S ⊆ F)
    (hFH : ∀ e ∈ F, e ∈ GH.edgeSet)
    (hdisj : ∀ a b, G0.Adj a b → s(a, b) ∉ F)
    (hμ_nn : ∀ r ∈ Finset.Icc 1 (Fintype.card V - 1), 0 ≤ μ r)
    (hlam_nn : ∀ k ∈ P.Ω, ∀ e ∈ F, 0 ≤ lam k e)
    (hv_nn : ∀ k ∈ P.Ω, 0 ≤ v k)
    (hu_nn : ∀ e ∈ F, 0 ≤ u e)
    (hdual_path : ∀ k ∈ P.Ω, ∀ (x y : V), k = s(x, y) →
      ∀ (p : GH.Walk x y), p.IsPath → (p.length : ℕ∞) < pairDist G0 k →
        P.π k * (∑ r ∈ Finset.Icc 1 (Fintype.card V - 1),
          if p.length ≤ r ∧ ltENat (r : ℝ) (pairDist G0 k) then μ r else 0)
          ≤ walkFailedCost (lam k) F p + v k)
    (hdual_edge : ∀ e ∈ F, ∑ k ∈ P.Ω, lam k e - u e ≤ c e)
    (hreach : P.univDeficit GH (addEdges G0 (S : Set (Sym2 V))) ≤ ε) :
    ∑ r ∈ Finset.Icc 1 (Fintype.card V - 1), μ r * (P.tailDeficit GH G0 (r : ℝ) - ε)
      - ∑ k ∈ P.Ω, v k - ∑ e ∈ F, u e
      ≤ ∑ e ∈ S, c e := by
  set GS := addEdges G0 (S : Set (Sym2 V))
  set Rset := Finset.Icc 1 (Fintype.card V - 1)
  have hG0_le_GS : G0 ≤ GS := le_addEdges G0 _
  -- Step 1: For every `r ∈ Rset`, `tailDeficit GH G0 r - ε ≤ tail G0 r - tail GS r`.
  have hrad_drop : ∀ r ∈ Rset,
      P.tailDeficit GH G0 (r : ℝ) - ε ≤ P.tail G0 (r : ℝ) - P.tail GS (r : ℝ) := by
    intro r _
    have hGS_le_ε : P.tailDeficit GH GS (r : ℝ) ≤ ε :=
      le_trans (le_csSup P.tail_diff_bddAbove ⟨(r : ℝ), rfl⟩) hreach
    unfold tailDeficit at hGS_le_ε ⊢
    linarith
  have h1 : ∑ r ∈ Rset, μ r * (P.tailDeficit GH G0 (r : ℝ) - ε)
      ≤ ∑ r ∈ Rset, μ r * (P.tail G0 (r : ℝ) - P.tail GS (r : ℝ)) :=
    Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hrad_drop r hr) (hμ_nn r hr)
  -- Step 2: Expand `tail G0 r - tail GS r` and exchange sums over `r ∈ Rset` and `k ∈ P.Ω`.
  have hexp : ∑ r ∈ Rset, μ r * (P.tail G0 (r : ℝ) - P.tail GS (r : ℝ))
      = ∑ k ∈ P.Ω, P.π k * (∑ r ∈ Rset,
          if ¬ ltENat (r : ℝ) (pairDist GS k) ∧ ltENat (r : ℝ) (pairDist G0 k) then μ r else 0) := by
    have hinner : ∀ r ∈ Rset,
        μ r * (P.tail G0 (r : ℝ) - P.tail GS (r : ℝ))
          = ∑ k ∈ P.Ω, P.π k *
              (if ¬ ltENat (r : ℝ) (pairDist GS k) ∧ ltENat (r : ℝ) (pairDist G0 k)
               then μ r else 0) := by
      intro r _
      unfold tail
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd : pairDist GS k ≤ pairDist G0 k := by
        induction k using Sym2.ind with | _ x y => exact edist_anti_graph hG0_le_GS x y
      by_cases hGS : ltENat (r : ℝ) (pairDist GS k)
      · have hG0 : ltENat (r : ℝ) (pairDist G0 k) := ltENat_mono hd hGS
        simp [hGS, hG0]
      · by_cases hG0 : ltENat (r : ℝ) (pairDist G0 k)
        · simp [hGS, hG0]; ring
        · simp [hGS, hG0]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  -- Step 3: Bound each `k ∈ P.Ω` via `hdual_path`.
  have h2 : ∑ k ∈ P.Ω, P.π k * (∑ r ∈ Rset,
        if ¬ ltENat (r : ℝ) (pairDist GS k) ∧ ltENat (r : ℝ) (pairDist G0 k) then μ r else 0)
      ≤ ∑ e ∈ S, (∑ k ∈ P.Ω, lam k e) + ∑ k ∈ P.Ω, v k := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hd_le : pairDist GS k ≤ pairDist G0 k := by
      induction k using Sym2.ind with | _ x y => exact edist_anti_graph hG0_le_GS x y
    rcases eq_or_lt_of_le hd_le with heq | hlt
    · have hzero : ∑ r ∈ Rset,
          (if ¬ ltENat (r : ℝ) (pairDist GS k) ∧ ltENat (r : ℝ) (pairDist G0 k) then μ r else 0) = 0 := by
        rw [heq]; simp
      rw [hzero, mul_zero]
      exact add_nonneg (Finset.sum_nonneg fun e he => hlam_nn k hk e (hSF he)) (hv_nn k hk)
    · induction k using Sym2.ind with
      | _ x y =>
        simp only [pairDist_mk] at hlt ⊢
        have hfin : GS.edist x y < ⊤ := lt_of_lt_of_le hlt le_top
        obtain ⟨p, hp, hlen, _, hcost⟩ :=
          exists_simple_path_of_addEdges hG0H (fun e he => hFH e (hSF he)) hdisj hfin
        have hplen_lt : (p.length : ℕ∞) < pairDist G0 s(x, y) := by
          simpa [pairDist_mk, hlen] using hlt
        have hdp := hdual_path s(x, y) hk x y rfl p hp hplen_lt
        have hfc := hcost (lam s(x, y)) (fun e he => hlam_nn s(x, y) hk e (hSF he))
        have hiff : ∀ r : ℕ, (¬ ltENat (r : ℝ) (pairDist GS s(x, y))) ↔ p.length ≤ r := by
          intro r
          rw [pairDist_mk, ← hlen, ltENat_nat, not_lt]
          exact_mod_cast Iff.rfl
        have hsum_eq : ∑ r ∈ Rset,
              (if ¬ ltENat (r : ℝ) (pairDist GS s(x, y)) ∧ ltENat (r : ℝ) (pairDist G0 s(x, y)) then μ r else 0)
            = ∑ r ∈ Rset,
              (if p.length ≤ r ∧ ltENat (r : ℝ) (pairDist G0 s(x, y)) then μ r else 0) :=
          Finset.sum_congr rfl fun r _ => by congr 1; exact propext (and_congr_left' (hiff r))
        have hgoal : P.π s(x, y) * ∑ r ∈ Rset,
              (if ¬ ltENat (r : ℝ) (pairDist GS s(x, y)) ∧ ltENat (r : ℝ) (pairDist G0 s(x, y)) then μ r else 0)
            ≤ ∑ e ∈ S, lam s(x, y) e + v s(x, y) := by
          rw [hsum_eq]
          linarith
        exact hgoal
  have h3 : ∑ e ∈ S, ∑ k ∈ P.Ω, lam k e ≤ ∑ e ∈ S, (c e + u e) :=
    Finset.sum_le_sum fun e he => by linarith [hdual_edge e (hSF he)]
  have h4 : ∑ e ∈ S, u e ≤ ∑ e ∈ F, u e :=
    Finset.sum_le_sum_of_subset_of_nonneg hSF fun e he _ => hu_nn e he
  rw [Finset.sum_add_distrib] at h3
  linarith

/-- **Universal Domination over `heterogeneous_knapsack_bound` (`cor:heterogeneous_knapsack`)**:
Setting `γ = μ`, `lam ≡ 0`, `v ≡ 0`, `u e = max 0 (μ * Γhat e - c e)` inside
`master_dual_speed_limit_schedule` is ALWAYS dual feasible for ANY `μ ≥ 0`, and at the
greedy ratio threshold `μ = 1 / ρstar` reproduces the exact optimal fractional-knapsack
lower bound `∑ e ∈ F, c e * xstar e`! -/
theorem master_dual_recovers_knapsack
    (P : DemandPrior V) {GH : SimpleGraph V} {F : Finset (Sym2 V)}
    {c Γhat xstar : Sym2 V → ℝ} {D_req ρstar : ℝ}
    (hc_pos : ∀ e ∈ F, 0 < c e)
    (hρ_pos : 0 < ρstar)
    (hxstar : ∀ e ∈ F, 0 ≤ xstar e ∧ xstar e ≤ 1)
    (hcov_eq : ∑ e ∈ F, Γhat e * xstar e = D_req)
    (hhi : ∀ e ∈ F, ρstar < Γhat e / c e → xstar e = 1)
    (hlo : ∀ e ∈ F, Γhat e / c e < ρstar → xstar e = 0) :
    let μ := 1 / ρstar
    let u : Sym2 V → ℝ := fun e => max 0 (μ * Γhat e - c e)
    (0 ≤ μ ∧ (∀ e ∈ F, 0 ≤ u e) ∧
      (∀ e ∈ F, ∑ _k ∈ P.Ω, (0 : ℝ) + μ * Γhat e - u e ≤ c e)) ∧
    μ * D_req - ∑ _k ∈ P.Ω, (0 : ℝ) - ∑ e ∈ F, u e = ∑ e ∈ F, c e * xstar e := by
  intro μ u
  have hμ_pos : 0 < μ := by positivity
  refine ⟨⟨le_of_lt hμ_pos, fun e _ => le_max_left _ _, fun e _ => by
    simp only [Finset.sum_const_zero, zero_add, u]
    linarith [le_max_right (0 : ℝ) (μ * Γhat e - c e)]⟩, ?_⟩
  simp only [Finset.sum_const_zero, sub_zero]
  rw [← hcov_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have hc := hc_pos e he
  simp only [u]
  rcases lt_trichotomy (Γhat e / c e) ρstar with hlt | heq | hgt
  · have hx0 : xstar e = 0 := hlo e he hlt
    have hneg : μ * Γhat e - c e ≤ 0 := by
      have h1 : Γhat e < ρstar * c e := (div_lt_iff₀ hc).mp hlt
      have h2 : μ * Γhat e < c e := by
        simp only [μ, one_div_mul_eq_div]
        exact (div_lt_iff₀ hρ_pos).mpr (by linarith)
      linarith
    rw [hx0, max_eq_left hneg]; ring
  · have hzero : μ * Γhat e - c e = 0 := by
      have h1 : Γhat e = ρstar * c e := (div_eq_iff (ne_of_gt hc)).mp heq
      simp only [μ]; rw [h1]; field_simp [ne_of_gt hρ_pos]; ring
    have hmul : μ * (Γhat e * xstar e) = c e * xstar e := by
      have : μ * Γhat e = c e := by linarith
      calc μ * (Γhat e * xstar e) = (μ * Γhat e) * xstar e := by ring
        _ = c e * xstar e := by rw [this]
    rw [hzero, max_self, sub_zero, hmul]
  · have hx1 : xstar e = 1 := hhi e he hgt
    have hpos : 0 ≤ μ * Γhat e - c e := by
      have h1 : ρstar * c e < Γhat e := (lt_div_iff₀ hc).mp hgt
      have h2 : c e < μ * Γhat e := by
        simp only [μ, one_div_mul_eq_div]
        exact (lt_div_iff₀ hρ_pos).mpr (by linarith)
      linarith
    rw [hx1, max_eq_right hpos]; ring

/-! #### Strict Separation 2: `Fin 6` Parallel-Serial 2-Corridor Graph (Example B.1)
    `N_LB^{2p,ex} = 2` AND `N_LB^{bud} = 2`, while explicit dual certifies `|S| ≥ 4 = N_w^*`! -/

section Separation2_TwoCorridor

/-- `G_0` has only the single edge `{0, 3}` (so `0-1-2` and `3-4-5` are two 2-edge failed corridors). -/
def C2_G0 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 3)}

/-- Healthy graph `G^H` with both corridors restored. -/
def C2_GH : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 3), s(0, 1), s(1, 2), s(3, 4), s(4, 5)}

/-- Failed edges `F = {{0,1},{1,2},{3,4},{4,5}}`. -/
def C2_F : Finset (Sym2 (Fin 6)) := {s(0, 1), s(1, 2), s(3, 4), s(4, 5)}

/-- Two communicating pairs `{0, 2}` and `{3, 5}`, equal prior `1/2` each. -/
noncomputable def C2_prior : DemandPrior (Fin 6) where
  Ω := {s(0, 2), s(3, 5)}
  hΩ_nonempty := ⟨s(0, 2), by simp⟩
  hΩ_nondiag := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> decide
  π := fun _ => (1 / 2 : ℝ)
  hπ_pos := fun _ _ => by norm_num
  hπ_sum := by
    have hne : (s(0, 2) : Sym2 (Fin 6)) ≠ s(3, 5) := by decide
    rw [Finset.sum_pair hne]; norm_num

lemma C2_GH_adj_iff (a b : Fin 6) :
    C2_GH.Adj a b ↔
      (s(a, b) = s(0, 3) ∨ s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨
        s(a, b) = s(3, 4) ∨ s(a, b) = s(4, 5)) ∧ a ≠ b := by
  simp [C2_GH, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]

lemma C2_G0_adj_iff (a b : Fin 6) :
    C2_G0.Adj a b ↔ s(a, b) = s(0, 3) ∧ a ≠ b := by
  simp [C2_G0, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]

lemma C2_G0_le_GH : C2_G0 ≤ C2_GH := by
  intro a b hab
  rw [C2_G0_adj_iff] at hab
  rw [C2_GH_adj_iff]
  exact ⟨Or.inl hab.1, hab.2⟩

lemma C2_G0_edist_02 : C2_G0.edist (0 : Fin 6) (2 : Fin 6) = ⊤ := by
  apply SimpleGraph.edist_eq_top_of_not_reachable
  rintro ⟨p⟩
  have hstep : ∀ a b : Fin 6, (s(a, b) = s(0, 3) ∧ a ≠ b) → (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) := by
    decide
  have hinv : ∀ {x y : Fin 6}, C2_G0.Walk x y → (x = 0 ∨ x = 3) → (y = 0 ∨ y = 3) := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha; exact ih (hstep a b ((C2_G0_adj_iff a b).mp hab) ha)
  have h2 := hinv p (Or.inl rfl)
  revert h2; decide

lemma C2_G0_edist_35 : C2_G0.edist (3 : Fin 6) (5 : Fin 6) = ⊤ := by
  apply SimpleGraph.edist_eq_top_of_not_reachable
  rintro ⟨p⟩
  have hstep : ∀ a b : Fin 6, (s(a, b) = s(0, 3) ∧ a ≠ b) → (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) := by
    decide
  have hinv : ∀ {x y : Fin 6}, C2_G0.Walk x y → (x = 0 ∨ x = 3) → (y = 0 ∨ y = 3) := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha; exact ih (hstep a b ((C2_G0_adj_iff a b).mp hab) ha)
  have h5 := hinv p (Or.inr rfl)
  revert h5; decide

/-- Corridor-1 weight `λ₁ = 1_{{0,1}, {1,2}}` and Corridor-2 weight `λ₂ = 1_{{3,4}, {4,5}}`. -/
def C2_lam (k e : Sym2 (Fin 6)) : ℝ :=
  if k = s(0, 2) then (if e = s(0, 1) ∨ e = s(1, 2) then 1 else 0)
  else if k = s(3, 5) then (if e = s(3, 4) ∨ e = s(4, 5) then 1 else 0)
  else 0

/-- Potential function measuring distance into corridor 1: `0` on `{0,3,4,5}`, `1` on `1`, `2` on `2`. -/
def C2_pot1 : Fin 6 → ℤ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 0 | 5 => 0

/-- Potential function measuring distance into corridor 2: `0` on `{0,1,2,3}`, `1` on `4`, `2` on `5`. -/
def C2_pot2 : Fin 6 → ℤ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2

lemma C2_walk_cost1_ge_two (p : C2_GH.Walk (0 : Fin 6) (2 : Fin 6)) :
    (2 : ℝ) ≤ walkFailedCost (C2_lam s(0, 2)) C2_F p := by
  have hstep : ∀ {x y : Fin 6} (q : C2_GH.Walk x y),
      ((C2_pot1 y - C2_pot1 x : ℤ) : ℝ) ≤ walkFailedCost (C2_lam s(0, 2)) C2_F q := by
    intro x y q
    induction q with
    | nil => simp [walkFailedCost]
    | @cons a b c hab q ih =>
      unfold walkFailedCost
      have h1 : ((C2_pot1 b - C2_pot1 a : ℤ) : ℝ) ≤
          (if s(a, b) ∈ C2_F then C2_lam s(0, 2) s(a, b) else 0) := by
        rw [C2_GH_adj_iff] at hab
        fin_cases a <;> fin_cases b <;> simp_all [C2_pot1, C2_F, C2_lam]
      have hcast : ((C2_pot1 c - C2_pot1 a : ℤ) : ℝ)
          = ((C2_pot1 b - C2_pot1 a : ℤ) : ℝ) + ((C2_pot1 c - C2_pot1 b : ℤ) : ℝ) := by
        push_cast; ring
      linarith
  have h02 := hstep p
  simpa [C2_pot1] using h02

lemma C2_walk_cost2_ge_two (p : C2_GH.Walk (3 : Fin 6) (5 : Fin 6)) :
    (2 : ℝ) ≤ walkFailedCost (C2_lam s(3, 5)) C2_F p := by
  have hstep : ∀ {x y : Fin 6} (q : C2_GH.Walk x y),
      ((C2_pot2 y - C2_pot2 x : ℤ) : ℝ) ≤ walkFailedCost (C2_lam s(3, 5)) C2_F q := by
    intro x y q
    induction q with
    | nil => simp [walkFailedCost]
    | @cons a b c hab q ih =>
      unfold walkFailedCost
      have h1 : ((C2_pot2 b - C2_pot2 a : ℤ) : ℝ) ≤
          (if s(a, b) ∈ C2_F then C2_lam s(3, 5) s(a, b) else 0) := by
        rw [C2_GH_adj_iff] at hab
        fin_cases a <;> fin_cases b <;> simp_all [C2_pot2, C2_F, C2_lam]
      have hcast : ((C2_pot2 c - C2_pot2 a : ℤ) : ℝ)
          = ((C2_pot2 b - C2_pot2 a : ℤ) : ℝ) + ((C2_pot2 c - C2_pot2 b : ℤ) : ℝ) := by
        push_cast; ring
      linarith
  have h35 := hstep p
  simpa [C2_pot2] using h35

lemma C2_walk_len_02_ge_two (p : C2_GH.Walk (0 : Fin 6) (2 : Fin 6)) : 2 ≤ p.length := by
  have h1 : ∀ a b : Fin 6,
      ((s(a, b) = s(0, 3) ∨ s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨
        s(a, b) = s(3, 4) ∨ s(a, b) = s(4, 5)) ∧ a ≠ b) →
      C2_pot1 b - C2_pot1 a ≤ 1 := by decide
  have hstep : ∀ {x y : Fin 6} (q : C2_GH.Walk x y),
      C2_pot1 y - C2_pot1 x ≤ (q.length : ℤ) := by
    intro x y q
    induction q with
    | nil => simp
    | @cons a b c hab q ih =>
      have hab' := h1 a b ((C2_GH_adj_iff a b).mp hab)
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega
  have h02 := hstep p; simp [C2_pot1] at h02; omega

lemma C2_walk_len_35_ge_two (p : C2_GH.Walk (3 : Fin 6) (5 : Fin 6)) : 2 ≤ p.length := by
  have h1 : ∀ a b : Fin 6,
      ((s(a, b) = s(0, 3) ∨ s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨
        s(a, b) = s(3, 4) ∨ s(a, b) = s(4, 5)) ∧ a ≠ b) →
      C2_pot2 b - C2_pot2 a ≤ 1 := by decide
  have hstep : ∀ {x y : Fin 6} (q : C2_GH.Walk x y),
      C2_pot2 y - C2_pot2 x ≤ (q.length : ℤ) := by
    intro x y q
    induction q with
    | nil => simp
    | @cons a b c hab q ih =>
      have hab' := h1 a b ((C2_GH_adj_iff a b).mp hab)
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega
  have h35 := hstep p; simp [C2_pot2] at h35; omega

/-- **Strict Separation 2 (`Fin 6` Parallel-Serial 2-Corridor Graph, Example B.1)**:
With Logistic profile `w = logistic 1 2` (`w(2) = 1/2`), target `A_tar = 9/20 = 0.45`:
1. The paper's exact two-phase bound has `twoPhaseBudget C2_F 5 (fun _ => 1/4) (fun _ => 0) (1/2) 2 = 1/2 ≥ 9/20` (`N_LB^{2p,ex} = 2`).
2. The budget distance floor alone ALSO fails at `q = 2`: `budUpperEnvelope ... 2 = 1/2 ≥ 9/20` (`N_LB^{bud} = 2`).
3. Yet instantiating `master_dual_speed_limit_subset` with `μ = 8, λ = C2_lam, v = 0, u = 0` proves
   `4 ≤ S.card` for EVERY target-reaching subset `S ⊆ C2_F` (`N_LB^{LP} = N_LB^{ess} = 4 = N_w^*`)! -/
theorem separation2_two_corridor :
    let w := logistic 1 2
    let A_tar : ℝ := 9 / 20
    -- (1) Paper's exact two-phase bound fails at q = 2
    A_tar ≤ twoPhaseBudget C2_F 5 (fun _ => (1 / 4 : ℝ)) (fun _ => 0) (1 / 2 : ℝ) 2 ∧
    -- (2) Budget distance floor alone fails at q = 2
    A_tar ≤ C2_prior.budUpperEnvelope C2_GH C2_F w 2 ∧
    -- (3) Explicit dual certifies |S| ≥ 4 for every target-reaching S ⊆ C2_F
    (∀ S : Finset (Sym2 (Fin 6)), S ⊆ C2_F →
      A_tar ≤ C2_prior.aggResponse (addEdges C2_G0 (S : Set (Sym2 (Fin 6)))) w →
      4 ≤ S.card) := by
  intro w A_tar
  have hw2 : w (2 : ℝ) = 1 / 2 := by
    simp [w, logistic]; norm_num
  have hw_anti : Antitone w := logistic_antitone zero_lt_one 2
  have hne_pairs : (s(0, 2) : Sym2 (Fin 6)) ≠ s(3, 5) := by decide
  refine ⟨?_, ?_, ?_⟩
  · -- (1) twoPhaseBudget at q = 2 is ≥ 1/2 ≥ 9/20
    have hmem2 : (2 : ℕ) ∈ Finset.range (min 2 (5 - 1) + 1) := by decide
    have hle := Finset.le_sup' (fun r =>
      min (topKSum C2_F (fun _ => (1 / 4 : ℝ)) r) (1 / 2 : ℝ) +
        topKSum C2_F (fun _ => (0 : ℝ)) (2 - r)) hmem2
    have htop2 : (1 / 2 : ℝ) ≤ topKSum C2_F (fun _ => (1 / 4 : ℝ)) 2 := by
      have hsub : ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 6))) ⊆ C2_F := by decide
      have hcard : ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 6))).card = 2 := by decide
      have h := sum_subset_le_topKSum hsub (fun _ => (1 / 4 : ℝ))
      rw [hcard] at h
      have hval : ∑ _e ∈ ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 6))), (1 / 4 : ℝ) = 1 / 2 := by
        rw [Finset.sum_const, hcard]; norm_num
      linarith
    have htop0 : (0 : ℝ) ≤ topKSum C2_F (fun _ => (0 : ℝ)) 0 := by
      have h := sum_subset_le_topKSum (Finset.empty_subset C2_F) (fun _ => (0 : ℝ))
      simpa using h
    unfold twoPhaseBudget
    have hmin : (1 / 2 : ℝ) ≤ min (topKSum C2_F (fun _ => (1 / 4 : ℝ)) 2) (1 / 2 : ℝ) :=
      le_min htop2 le_rfl
    have : (2 - 2 : ℕ) = 0 := rfl
    rw [this] at hle
    linarith [show A_tar ≤ (1 / 2 : ℝ) by norm_num [A_tar]]
  · -- (2) budUpperEnvelope at q = 2 is 1/2 ≥ 9/20
    have hbud02 : budDistFloor C2_GH C2_F 2 s(0, 2) ≤ 2 := by
      have h01 : C2_GH.Adj 0 1 := (C2_GH_adj_iff 0 1).mpr (by decide)
      have h12 : C2_GH.Adj 1 2 := (C2_GH_adj_iff 1 2).mpr (by decide)
      let p : C2_GH.Walk 0 2 := .cons h01 (.cons h12 .nil)
      have hp : p.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        show ([0, 1, 2] : List (Fin 6)).Nodup
        decide
      have hcnt : walkFailedCount C2_F p ≤ 2 := by
        have hm1 : s(0, 1) ∈ C2_F := by decide
        have hm2 : s(1, 2) ∈ C2_F := by decide
        simp [p, walkFailedCount, hm1, hm2]
      exact sInf_le ⟨p, hp, hcnt, rfl⟩
    have hbud35 : budDistFloor C2_GH C2_F 2 s(3, 5) ≤ 2 := by
      have h34 : C2_GH.Adj 3 4 := (C2_GH_adj_iff 3 4).mpr (by decide)
      have h45 : C2_GH.Adj 4 5 := (C2_GH_adj_iff 4 5).mpr (by decide)
      let p : C2_GH.Walk 3 5 := .cons h34 (.cons h45 .nil)
      have hp : p.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        show ([3, 4, 5] : List (Fin 6)).Nodup
        decide
      have hcnt : walkFailedCount C2_F p ≤ 2 := by
        have hm1 : s(3, 4) ∈ C2_F := by decide
        have hm2 : s(4, 5) ∈ C2_F := by decide
        simp [p, walkFailedCount, hm1, hm2]
      exact sInf_le ⟨p, hp, hcnt, rfl⟩
    have hw_ge : ∀ h : ℕ∞, h ≤ 2 → (1 / 2 : ℝ) ≤ evalExt w h := by
      intro h hh
      cases h with
      | top => exact absurd hh (by simp)
      | coe m =>
        have hm : (m : ℝ) ≤ 2 := by exact_mod_cast ENat.natCast_le_natCast.mp hh
        simpa [evalExt_nat, hw2] using hw_anti hm
    unfold budUpperEnvelope C2_prior
    rw [Finset.sum_pair hne_pairs]
    have h1 := hw_ge _ hbud02
    have h2 := hw_ge _ hbud35
    norm_num [A_tar] at *
    linarith
  · -- (3) Master dual with μ = 8, lam = C2_lam, v = 0, u = 0
    intro S hSF hreach
    have hA0 : C2_prior.aggResponse C2_G0 w = 0 := by
      unfold aggResponse C2_prior
      rw [Finset.sum_pair hne_pairs]
      simp [pairDist_mk, C2_G0_edist_02, C2_G0_edist_35]
    have hdual := C2_prior.master_dual_speed_limit_subset
      (GH := C2_GH) (G0 := C2_G0) (F := C2_F) (S := S)
      (w := w) (c := fun _ => (1 : ℝ)) (A_tar := A_tar) (μ := 8)
      C2_lam (fun _ => 0) (fun _ => 0)
      C2_G0_le_GH hSF
      (by intro e he
          simp only [C2_F, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;>
            exact (C2_GH_adj_iff _ _).mpr (by decide))
      (by intro a b hab
          rw [C2_G0_adj_iff] at hab
          have : s(a, b) = s(0, 3) := hab.1
          rw [this]; decide)
      (by norm_num)
      (by intro k _ e _; unfold C2_lam; split_ifs <;> norm_num)
      (by intro _ _; exact le_rfl)
      (by intro _ _; exact le_rfl)
      (by
        intro k hk x y hxy p _ _
        simp only [C2_prior, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · -- k = s(0, 2)
          have hxy' := Sym2.eq_iff.mp hxy
          have hplen : 2 ≤ p.length := by
            rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact C2_walk_len_02_ge_two p
            · simpa using C2_walk_len_02_ge_two p.reverse
          have hcost : (2 : ℝ) ≤ walkFailedCost (C2_lam s(0, 2)) C2_F p := by
            rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact C2_walk_cost1_ge_two p
            · rw [← walkFailedCost_reverse]; exact C2_walk_cost1_ge_two p.reverse
          have hw_le : w (p.length : ℝ) ≤ 1 / 2 := by
            rw [← hw2]; exact hw_anti (by exact_mod_cast hplen)
          simp only [C2_prior, pairDist_mk, C2_G0_edist_02, evalExt_top, sub_zero, add_zero]
          linarith
        · -- k = s(3, 5)
          have hxy' := Sym2.eq_iff.mp hxy
          have hplen : 2 ≤ p.length := by
            rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact C2_walk_len_35_ge_two p
            · simpa using C2_walk_len_35_ge_two p.reverse
          have hcost : (2 : ℝ) ≤ walkFailedCost (C2_lam s(3, 5)) C2_F p := by
            rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact C2_walk_cost2_ge_two p
            · rw [← walkFailedCost_reverse]; exact C2_walk_cost2_ge_two p.reverse
          have hw_le : w (p.length : ℝ) ≤ 1 / 2 := by
            rw [← hw2]; exact hw_anti (by exact_mod_cast hplen)
          simp only [C2_prior, pairDist_mk, C2_G0_edist_35, evalExt_top, sub_zero, add_zero]
          linarith)
      (by
        intro e he
        simp only [C2_prior, sub_zero]
        rw [Finset.sum_pair hne_pairs]
        simp only [C2_F, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [C2_lam])
      hreach
    rw [hA0, Finset.sum_const_zero, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hdual
    have hreal : (18 / 5 : ℝ) ≤ (S.card : ℝ) := by norm_num [A_tar] at hdual; linarith
    have hnat : (3 : ℝ) < (S.card : ℝ) := by linarith
    have hlt : 3 < S.card := by exact_mod_cast hnat
    omega

end Separation2_TwoCorridor

end Block2_PathLPDuals

/-! ============================================================================
    BLOCK 3: Combinatorial Direction A — Disjoint-Role Two-Phase Budgets,
             Heterogeneous 3-Scalar Dual, & Twin-Star Strict Separations
    ============================================================================ -/

section Block3_DisjointRole

/-- Feasible disjoint role pairs `(R, S)` with `R ⊆ F_R`, `S ⊆ F_S`, `|R| = r`, `|S| = q - r`,
and `Disjoint R S`. -/
def disjRolePairs {α : Type*} [DecidableEq α] (F_R F_S : Finset α) (q r : ℕ) :
    Finset (Finset α × Finset α) :=
  (F_R.powersetCard r ×ˢ F_S.powersetCard (q - r)).filter (fun p => Disjoint p.1 p.2)

/-- Exact integer disjoint-role budget at split `(q, r)`:
`B^{match,int}(q, r) = max_{R ∩ S = ∅} [min(∑_R gRec, Δ) + ∑_S gSh]` (0 if infeasible). -/
noncomputable def disjRoleBudgetAt {α : Type*} [DecidableEq α]
    (F_R F_S : Finset α) (gRec gSh : α → ℝ) (Δ : ℝ) (q r : ℕ) : ℝ :=
  if h : (disjRolePairs F_R F_S q r).Nonempty then
    (disjRolePairs F_R F_S q r).sup' h fun p =>
      min (∑ e ∈ p.1, gRec e) Δ + ∑ e ∈ p.2, gSh e
  else 0

/-- Parametric linearized disjoint-role maximum `Φ_{disj}^{(λ)}(q, r)` (0 if infeasible). -/
noncomputable def phiDisj {α : Type*} [DecidableEq α]
    (F_R F_S : Finset α) (gRec gSh : α → ℝ) (lam : ℝ) (q r : ℕ) : ℝ :=
  if h : (disjRolePairs F_R F_S q r).Nonempty then
    (disjRolePairs F_R F_S q r).sup' h fun p =>
      (∑ e ∈ p.1, lam * gRec e) + ∑ e ∈ p.2, gSh e
  else 0

/-- Two-point disjoint-role budget at split `(q, r)`:
`B^{match,2pt}(q, r) = min(Φ_{disj}^{(1)}(q, r), Δ + Φ_{disj}^{(0)}(q, r))` (0 if infeasible). -/
noncomputable def twoPointMatchBudgetAt {α : Type*} [DecidableEq α]
    (F_R F_S : Finset α) (gRec gSh : α → ℝ) (Δ : ℝ) (q r : ℕ) : ℝ :=
  if (disjRolePairs F_R F_S q r).Nonempty then
    min (phiDisj F_R F_S gRec gSh 1 q r) (Δ + phiDisj F_R F_S gRec gSh 0 q r)
  else 0

/-- Exact integer disjoint-role budget maximized over `r ∈ {0, ..., min(q, c0 - 1)}`. -/
noncomputable def disjRoleBudget {α : Type*} [DecidableEq α]
    (F_R F_S : Finset α) (c0 : ℕ) (gRec gSh : α → ℝ) (Δ : ℝ) (q : ℕ) : ℝ :=
  (Finset.range (min q (c0 - 1) + 1)).sup' (by simp) fun r =>
    disjRoleBudgetAt F_R F_S gRec gSh Δ q r

/-- `O(c_0 |F| log |F|)` two-point disjoint-role budget maximized over `r ∈ {0, ..., min(q, c0 - 1)}`. -/
noncomputable def twoPointMatchBudget {α : Type*} [DecidableEq α]
    (F_R F_S : Finset α) (c0 : ℕ) (gRec gSh : α → ℝ) (Δ : ℝ) (q : ℕ) : ℝ :=
  (Finset.range (min q (c0 - 1) + 1)).sup' (by simp) fun r =>
    twoPointMatchBudgetAt F_R F_S gRec gSh Δ q r

/-- **Lagrangian inequality for any `λ ∈ [0, 1]`**:
`B^{match,int}(q, r) ≤ (1 - λ) Δ + Φ_{disj}^{(λ)}(q, r)` whenever feasible. -/
lemma disjRoleBudgetAt_le_lagrangian {α : Type*} [DecidableEq α]
    (F_R F_S : Finset α) (gRec gSh : α → ℝ) (Δ lam : ℝ) (q r : ℕ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hne : (disjRolePairs F_R F_S q r).Nonempty) :
    disjRoleBudgetAt F_R F_S gRec gSh Δ q r
      ≤ (1 - lam) * Δ + phiDisj F_R F_S gRec gSh lam q r := by
  unfold disjRoleBudgetAt phiDisj
  rw [dif_pos hne, dif_pos hne]
  refine Finset.sup'_le hne _ fun p hp => ?_
  have hmin : min (∑ e ∈ p.1, gRec e) Δ ≤ lam * (∑ e ∈ p.1, gRec e) + (1 - lam) * Δ := by
    have h1 := min_le_left (∑ e ∈ p.1, gRec e) Δ
    have h2 := min_le_right (∑ e ∈ p.1, gRec e) Δ
    nlinarith
  have hsup := Finset.le_sup' (fun p' : Finset α × Finset α =>
    (∑ e ∈ p'.1, lam * gRec e) + ∑ e ∈ p'.2, gSh e) hp
  rw [Finset.mul_sum] at hmin
  linarith

/-- **Domination chain at every split `(q, r)`**:
`B^{match,int}(q, r) ≤ B^{match,2pt}(q, r) ≤ min(topKSum F gRec r, Δ) + topKSum F gSh (q - r)`. -/
lemma disjRoleBudgetAt_le_twoPoint_le_twoPhase {α : Type*} [DecidableEq α]
    (F F_R F_S : Finset α) (gRec gSh : α → ℝ) (Δ : ℝ) (q r : ℕ)
    (hFR : F_R ⊆ F) (hFS : F_S ⊆ F)
    (hgRec_nn : ∀ e ∈ F, 0 ≤ gRec e) (hgSh_nn : ∀ e ∈ F, 0 ≤ gSh e) (hΔ_nn : 0 ≤ Δ) :
    disjRoleBudgetAt F_R F_S gRec gSh Δ q r ≤ twoPointMatchBudgetAt F_R F_S gRec gSh Δ q r ∧
    twoPointMatchBudgetAt F_R F_S gRec gSh Δ q r
      ≤ min (topKSum F gRec r) Δ + topKSum F gSh (q - r) := by
  by_cases hne : (disjRolePairs F_R F_S q r).Nonempty
  · constructor
    · unfold twoPointMatchBudgetAt
      rw [if_pos hne]
      have h1 := disjRoleBudgetAt_le_lagrangian F_R F_S gRec gSh Δ 1 q r zero_le_one le_rfl hne
      have h0 := disjRoleBudgetAt_le_lagrangian F_R F_S gRec gSh Δ 0 q r le_rfl zero_le_one hne
      refine le_min (by linarith) (by linarith)
    · unfold twoPointMatchBudgetAt
      rw [if_pos hne]
      have hphi1 : phiDisj F_R F_S gRec gSh 1 q r
          ≤ topKSum F gRec r + topKSum F gSh (q - r) := by
        unfold phiDisj; rw [dif_pos hne]
        refine Finset.sup'_le hne _ fun p hp => ?_
        have hp_mem := (Finset.mem_filter.mp hp).1
        rcases Finset.mem_product.mp hp_mem with ⟨hp1, hp2⟩
        rcases Finset.mem_powersetCard.mp hp1 with ⟨hsub1, hcard1⟩
        rcases Finset.mem_powersetCard.mp hp2 with ⟨hsub2, hcard2⟩
        have h1 : ∑ e ∈ p.1, 1 * gRec e ≤ topKSum F gRec r := by
          simpa [hcard1] using sum_subset_le_topKSum (hsub1.trans hFR) gRec
        have h2 : ∑ e ∈ p.2, gSh e ≤ topKSum F gSh (q - r) := by
          simpa [hcard2] using sum_subset_le_topKSum (hsub2.trans hFS) gSh
        linarith
      have hphi0 : phiDisj F_R F_S gRec gSh 0 q r ≤ topKSum F gSh (q - r) := by
        unfold phiDisj; rw [dif_pos hne]
        refine Finset.sup'_le hne _ fun p hp => ?_
        have hp_mem := (Finset.mem_filter.mp hp).1
        rcases Finset.mem_product.mp hp_mem with ⟨_, hp2⟩
        rcases Finset.mem_powersetCard.mp hp2 with ⟨hsub2, hcard2⟩
        have h2 : ∑ e ∈ p.2, gSh e ≤ topKSum F gSh (q - r) := by
          simpa [hcard2] using sum_subset_le_topKSum (hsub2.trans hFS) gSh
        simpa using h2
      have hmin_add : min (topKSum F gRec r) Δ + topKSum F gSh (q - r)
          = min (topKSum F gRec r + topKSum F gSh (q - r)) (Δ + topKSum F gSh (q - r)) :=
        (min_add_add_right (topKSum F gRec r) Δ (topKSum F gSh (q - r))).symm
      rw [hmin_add]
      exact min_le_min hphi1 (by linarith)
  · have htop_nn : ∀ (f : α → ℝ) (k : ℕ), (∀ e ∈ F, 0 ≤ f e) → 0 ≤ topKSum F f k := by
      intro f k hf
      unfold topKSum; split_ifs with hne_k
      · obtain ⟨S, hS⟩ := hne_k
        exact le_trans (Finset.sum_nonneg fun e he => hf e ((Finset.mem_powersetCard.mp hS).1 he))
          (Finset.le_sup' (fun T => ∑ e ∈ T, f e) hS)
      · exact le_rfl
    unfold disjRoleBudgetAt twoPointMatchBudgetAt
    rw [dif_neg hne, if_neg hne]
    refine ⟨le_rfl, add_nonneg (le_min (htop_nn gRec r hgRec_nn) hΔ_nn) (htop_nn gSh (q - r) hgSh_nn)⟩

/-- **Theorem 1a (Soundness & Full Dominance Chain of No-Double-Count Two-Phase Budgets)**:
For every target-reaching single-edge schedule restoring `q` distinct edges from `F`,
`D_req ≤ disjRoleBudget ≤ twoPointMatchBudget ≤ twoPhaseBudget`! -/
theorem two_phase_disj_role_sound_and_dom
    [Fintype V] [Nonempty V] (P : DemandPrior V)
    {GH : SimpleGraph V} {F F_R F_S : Finset (Sym2 V)} {w : ℝ → ℝ} {q : ℕ}
    (G : ℕ → SimpleGraph V) (u_e v_e : ℕ → V)
    (gRec gSh : Sym2 V → ℝ) {A_tar : ℝ}
    (hw_anti : Antitone (fun m : ℕ => w (m : ℝ)))
    (hw_nn : ∀ m : ℕ, 0 ≤ w (m : ℝ))
    (hFR : F_R ⊆ F) (hFS : F_S ⊆ F)
    (hgRec_nn : ∀ e ∈ F, 0 ≤ gRec e) (hgSh_nn : ∀ e ∈ F, 0 ≤ gSh e)
    (hstep_def : ∀ ℓ < q, G (ℓ + 1) = addEdge (G ℓ) (u_e ℓ) (v_e ℓ))
    (hne_uv : ∀ ℓ < q, u_e ℓ ≠ v_e ℓ)
    (hmem_R : ∀ ℓ < q, (G ℓ).edist (u_e ℓ) (v_e ℓ) = ⊤ → s(u_e ℓ, v_e ℓ) ∈ F_R)
    (hmem_S : ∀ ℓ < q, (G ℓ).edist (u_e ℓ) (v_e ℓ) < ⊤ → s(u_e ℓ, v_e ℓ) ∈ F_S)
    (hinj_e : Set.InjOn (fun ℓ => s(u_e ℓ, v_e ℓ)) (Finset.range q : Set ℕ))
    (hsub_H : ∀ ℓ ≤ q, G ℓ ≤ GH)
    (hgRec : ∀ ℓ < q, (G ℓ).edist (u_e ℓ) (v_e ℓ) = ⊤ →
      P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ gRec s(u_e ℓ, v_e ℓ))
    (hgSh : ∀ ℓ < q, (G ℓ).edist (u_e ℓ) (v_e ℓ) < ⊤ →
      P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ gSh s(u_e ℓ, v_e ℓ))
    (hreach : A_tar ≤ P.aggResponse (G q) w) :
    letI := Classical.decRel (G 0).Reachable
    let c0 := Fintype.card (G 0).ConnectedComponent
    let Δ := P.recBudget GH (G 0) w
    let D_req := A_tar - P.aggResponse (G 0) w
    D_req ≤ disjRoleBudget F_R F_S c0 gRec gSh Δ q ∧
    disjRoleBudget F_R F_S c0 gRec gSh Δ q ≤ twoPointMatchBudget F_R F_S c0 gRec gSh Δ q ∧
    twoPointMatchBudget F_R F_S c0 gRec gSh Δ q ≤ twoPhaseBudget F c0 gRec gSh Δ q := by
  classical
  intro c0 Δ D_req
  have hΔ_nn : 0 ≤ Δ := by
    unfold Δ recBudget
    refine Finset.sum_nonneg fun k hk => mul_nonneg (P.π_nonneg (Finset.mem_filter.mp hk).1) ?_
    cases pairDist GH k with | top => exact le_rfl | coe n => exact hw_nn n
  -- Domination chain across all `r` immediately from `disjRoleBudgetAt_le_twoPoint_le_twoPhase`:
  have hdom1 : disjRoleBudget F_R F_S c0 gRec gSh Δ q
      ≤ twoPointMatchBudget F_R F_S c0 gRec gSh Δ q := by
    unfold disjRoleBudget twoPointMatchBudget
    refine Finset.sup'_le _ _ fun r hr => le_trans
      (disjRoleBudgetAt_le_twoPoint_le_twoPhase F F_R F_S gRec gSh Δ q r hFR hFS hgRec_nn hgSh_nn hΔ_nn).1
      (Finset.le_sup' (fun r => twoPointMatchBudgetAt F_R F_S gRec gSh Δ q r) hr)
  have hdom2 : twoPointMatchBudget F_R F_S c0 gRec gSh Δ q
      ≤ twoPhaseBudget F c0 gRec gSh Δ q := by
    unfold twoPointMatchBudget twoPhaseBudget
    refine Finset.sup'_le _ _ fun r hr => le_trans
      (disjRoleBudgetAt_le_twoPoint_le_twoPhase F F_R F_S gRec gSh Δ q r hFR hFS hgRec_nn hgSh_nn hΔ_nn).2
      (Finset.le_sup' (fun r => min (topKSum F gRec r) Δ + topKSum F gSh (q - r)) hr)
  -- Soundness: partition `range q` into `ℛ` and `𝒮`, map to disjoint `(R, S)`.
  let ℛ : Finset ℕ := (Finset.range q).filter fun ℓ => (G ℓ).edist (u_e ℓ) (v_e ℓ) = ⊤
  let 𝒮 : Finset ℕ := (Finset.range q).filter fun ℓ => (G ℓ).edist (u_e ℓ) (v_e ℓ) < ⊤
  have hpart_disj : Disjoint ℛ 𝒮 := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; exact lt_irrefl ⊤ e2
  have hpart_union : ℛ ∪ 𝒮 = Finset.range q := by
    ext ℓ; simp only [ℛ, 𝒮, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases ht : (G ℓ).edist (u_e ℓ) (v_e ℓ) = ⊤
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr ⟨h, lt_top_iff_ne_top.mpr ht⟩
  have hcard_sum : ℛ.card + 𝒮.card = q := by
    rw [← Finset.card_union_of_disjoint hpart_disj, hpart_union, Finset.card_range]
  -- Component bound `ℛ.card ≤ c0 - 1`:
  have hcomp_bound : ∀ m ≤ q,
      Fintype.card (G m).ConnectedComponent + ((Finset.range m).filter fun ℓ =>
        (G ℓ).edist (u_e ℓ) (v_e ℓ) = ⊤).card
      ≤ Fintype.card (G 0).ConnectedComponent := by
    intro m hm; induction m with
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
          rw [hstep_def k hk_lt]; exact card_connectedComponent_addEdge_lt (G k) hnotr
        omega
      · rw [if_neg ht]
        have hle_c : Fintype.card (G (k + 1)).ConnectedComponent ≤
            Fintype.card (G k).ConnectedComponent := by
          rw [hstep_def k hk_lt]; exact card_connectedComponent_addEdge_le (G k) (u_e k) (v_e k)
        omega
  have hc_pos_q : 1 ≤ Fintype.card (G q).ConnectedComponent := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    exact Fintype.card_pos_iff.mpr ⟨(G q).connectedComponentMk v0⟩
  have hR_le_min : ℛ.card ≤ min q (c0 - 1) := by
    have h := hcomp_bound q le_rfl
    change Fintype.card (G q).ConnectedComponent + ℛ.card ≤ c0 at h
    exact le_min (by omega) (by omega)
  -- Reconnection budget cap `∑_{ℓ ∈ ℛ} Γ_w ≤ Δ`:
  have hmono_chain : ∀ a b, a ≤ b → b ≤ q → G a ≤ G b := by
    intro a b hab hbq; induction b with
    | zero => have ha := Nat.eq_zero_of_le_zero hab; subst ha; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt (Nat.lt_of_succ_le hbq)))
          (by rw [hstep_def k (Nat.lt_of_succ_le hbq)]; exact le_addEdge _ _ _)
  have hrec_budget_le : ∑ ℓ ∈ ℛ, P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ Δ := by
    have hrew : ∑ ℓ ∈ ℛ, P.repairGain (G ℓ) (G (ℓ + 1)) w
        = ∑ ℓ ∈ ℛ, ∑ k ∈ P.newlyConnected (G ℓ) (G (ℓ + 1)),
            P.π k * evalExt w (pairDist (G (ℓ + 1)) k) := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1
      rw [hstep_def ℓ hlt]
      exact (P.single_edge_gain_dichotomy (G ℓ) (hne_uv ℓ hlt) w).1 (Finset.mem_filter.mp hℓ).2 |>.2
    rw [hrew]
    have hle_each : ∑ ℓ ∈ ℛ, ∑ k ∈ P.newlyConnected (G ℓ) (G (ℓ + 1)),
          P.π k * evalExt w (pairDist (G (ℓ + 1)) k)
        ≤ ∑ ℓ ∈ ℛ, ∑ k ∈ P.newlyConnected (G ℓ) (G (ℓ + 1)),
            P.π k * evalExt w (pairDist GH k) := by
      refine Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun k hk => ?_
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1
      have hkΩ := (Finset.mem_filter.mp hk).1
      have hd_le : pairDist GH k ≤ pairDist (G (ℓ + 1)) k := by
        induction k using Sym2.ind with | _ x y => exact edist_anti_graph (hsub_H (ℓ + 1) hlt) x y
      have hfin_next := (Finset.mem_filter.mp hk).2.2
      obtain ⟨n1, hn1⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin_next)
      obtain ⟨nH, hnH⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hd_le hfin_next))
      rw [← hn1, ← hnH, evalExt_nat, evalExt_nat]
      exact mul_le_mul_of_nonneg_left
        (hw_anti (ENat.natCast_le_natCast.mp (by rw [hnH, hn1]; exact hd_le))) (P.π_nonneg hkΩ)
    have hpair_disj : Set.PairwiseDisjoint (ℛ : Set ℕ)
        (fun ℓ => P.newlyConnected (G ℓ) (G (ℓ + 1))) := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro k hk1 hk2
      have hlt1 := Finset.mem_range.mp (Finset.mem_filter.mp hℓ₁).1
      have hlt2 := Finset.mem_range.mp (Finset.mem_filter.mp hℓ₂).1
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hd : pairDist (G ℓ₂) k ≤ pairDist (G (ℓ₁ + 1)) k := by
          induction k using Sym2.ind with
          | _ x y => exact edist_anti_graph (hmono_chain (ℓ₁ + 1) ℓ₂ h12 (Nat.le_of_lt hlt2)) x y
        rw [(Finset.mem_filter.mp hk2).2.1] at hd
        exact (not_lt_of_ge hd) (Finset.mem_filter.mp hk1).2.2
      · have hd : pairDist (G ℓ₁) k ≤ pairDist (G (ℓ₂ + 1)) k := by
          induction k using Sym2.ind with
          | _ x y => exact edist_anti_graph (hmono_chain (ℓ₂ + 1) ℓ₁ h21 (Nat.le_of_lt hlt1)) x y
        rw [(Finset.mem_filter.mp hk1).2.1] at hd
        exact (not_lt_of_ge hd) (Finset.mem_filter.mp hk2).2.2
    have hbiUnion_sub : ℛ.biUnion (fun ℓ => P.newlyConnected (G ℓ) (G (ℓ + 1)))
        ⊆ P.Ω.filter (fun k => pairDist (G 0) k = ⊤) := by
      intro k hk
      rcases Finset.mem_biUnion.mp hk with ⟨ℓ, hℓ, hkℓ⟩
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1
      have hd : pairDist (G ℓ) k ≤ pairDist (G 0) k := by
        induction k using Sym2.ind with
        | _ x y => exact edist_anti_graph (hmono_chain 0 ℓ (Nat.zero_le ℓ) (Nat.le_of_lt hlt)) x y
      rw [(Finset.mem_filter.mp hkℓ).2.1] at hd
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hkℓ).1, top_unique hd⟩
    refine le_trans hle_each ?_
    rw [← Finset.sum_biUnion hpair_disj]
    unfold Δ recBudget
    refine Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub fun k hk _ =>
      mul_nonneg (P.π_nonneg (Finset.mem_filter.mp hk).1)
        (by cases pairDist GH k with | top => exact le_rfl | coe n => exact hw_nn n)
  -- Map `ℛ` and `𝒮` to disjoint edge sets `R ⊆ F_R` and `S ⊆ F_S`:
  let edgeOf : ℕ → Sym2 V := fun ℓ => s(u_e ℓ, v_e ℓ)
  let R := ℛ.image edgeOf
  let S := 𝒮.image edgeOf
  have hinjR : Set.InjOn edgeOf (ℛ : Set ℕ) := hinj_e.mono fun ℓ hℓ => (Finset.mem_filter.mp hℓ).1
  have hinjS : Set.InjOn edgeOf (𝒮 : Set ℕ) := hinj_e.mono fun ℓ hℓ => (Finset.mem_filter.mp hℓ).1
  have hR_sub : R ⊆ F_R := by
    intro e he; rcases Finset.mem_image.mp he with ⟨ℓ, hℓ, rfl⟩
    exact hmem_R ℓ (Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1) (Finset.mem_filter.mp hℓ).2
  have hS_sub : S ⊆ F_S := by
    intro e he; rcases Finset.mem_image.mp he with ⟨ℓ, hℓ, rfl⟩
    exact hmem_S ℓ (Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1) (Finset.mem_filter.mp hℓ).2
  have hR_card : R.card = ℛ.card := Finset.card_image_of_injOn hinjR
  have hS_card : S.card = q - ℛ.card := by rw [Finset.card_image_of_injOn hinjS]; omega
  have hRS_disj : Disjoint R S := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨ℓ₁, hℓ₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨ℓ₂, hℓ₂, heq⟩
    have h12 : ℓ₁ = ℓ₂ :=
      hinj_e (Finset.mem_filter.mp hℓ₁).1 (Finset.mem_filter.mp hℓ₂).1 heq.symm
    subst h12
    exact Finset.disjoint_left.mp hpart_disj hℓ₁ hℓ₂
  have hpair_mem : (R, S) ∈ disjRolePairs F_R F_S q ℛ.card := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hRS_disj⟩
    · exact Finset.mem_powersetCard.mpr ⟨hR_sub, hR_card⟩
    · exact Finset.mem_powersetCard.mpr ⟨hS_sub, hS_card⟩
  have hsum_R : ∑ ℓ ∈ ℛ, P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ ∑ e ∈ R, gRec e := by
    rw [Finset.sum_image (fun a ha b hb h => hinjR ha hb h)]
    exact Finset.sum_le_sum fun ℓ hℓ =>
      hgRec ℓ (Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1) (Finset.mem_filter.mp hℓ).2
  have hsum_S : ∑ ℓ ∈ 𝒮, P.repairGain (G ℓ) (G (ℓ + 1)) w ≤ ∑ e ∈ S, gSh e := by
    rw [Finset.sum_image (fun a ha b hb h => hinjS ha hb h)]
    exact Finset.sum_le_sum fun ℓ hℓ =>
      hgSh ℓ (Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1) (Finset.mem_filter.mp hℓ).2
  have hteles : P.aggResponse (G q) w - P.aggResponse (G 0) w
      = (∑ ℓ ∈ ℛ, P.repairGain (G ℓ) (G (ℓ + 1)) w) +
        (∑ ℓ ∈ 𝒮, P.repairGain (G ℓ) (G (ℓ + 1)) w) := by
    rw [← Finset.sum_union hpart_disj, hpart_union]
    have hgen : ∀ n : ℕ, P.aggResponse (G n) w - P.aggResponse (G 0) w
        = ∑ ℓ ∈ Finset.range n, P.repairGain (G ℓ) (G (ℓ + 1)) w := by
      intro n; induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; unfold repairGain; ring
    exact hgen q
  have hsound : D_req ≤ disjRoleBudget F_R F_S c0 gRec gSh Δ q := by
    have hle_at : D_req ≤ disjRoleBudgetAt F_R F_S gRec gSh Δ q ℛ.card := by
      unfold disjRoleBudgetAt
      rw [dif_pos ⟨(R, S), hpair_mem⟩]
      have hsup := Finset.le_sup' (fun p : Finset (Sym2 V) × Finset (Sym2 V) =>
        min (∑ e ∈ p.1, gRec e) Δ + ∑ e ∈ p.2, gSh e) hpair_mem
      have hmin := le_min hsum_R hrec_budget_le
      linarith
    have hmem_r : ℛ.card ∈ Finset.range (min q (c0 - 1) + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hR_le_min)
    exact le_trans hle_at (Finset.le_sup' (fun r => disjRoleBudgetAt F_R F_S gRec gSh Δ q r) hmem_r)
  exact ⟨hsound, hdom1, hdom2⟩

/-- Explicit 3-scalar heterogeneous two-phase dual certificate `𝒟(μ, λ, ν)` (Theorem 1b). -/
noncomputable def twoPhaseHeteroDual {α : Type*} [DecidableEq α]
    (F F_R F_S : Finset α) (c gRec gSh : α → ℝ) (c0 : ℕ) (Δ D_req μ lam ν : ℝ) : ℝ :=
  μ * (D_req - (1 - lam) * Δ) - ν * ((c0 - 1 : ℕ) : ℝ) -
    ∑ e ∈ F, max 0 (max
      ((if e ∈ F_R then μ * lam * gRec e - ν - c e else 0))
      ((if e ∈ F_S then μ * gSh e - c e else 0)))

/-- **Theorem 1b (Heterogeneous-Cost Two-Phase 3-Scalar Dual Certificate & Domination over `cor:heterogeneous_knapsack`)**:
1. For EVERY `μ ≥ 0`, `λ ∈ [0, 1]`, `ν ≥ 0`, and EVERY feasible `(xRec, xSh, z)` of the two-phase LP,
   `𝒟(μ, λ, ν) ≤ ∑_{e ∈ F} c(e) (xRec e + xSh e)`.
2. Every feasible `(xRec, xSh, z)` yields a feasible `x e = xRec e + xSh e` of the single-phase
   covering knapsack (`cor:heterogeneous_knapsack`) with `Γhat e = max(gRec e, gSh e)` at identical cost! -/
theorem two_phase_hetero_dual_cert_and_dom {α : Type*} [DecidableEq α]
    (F F_R F_S : Finset α) (c gRec gSh : α → ℝ) (c0 : ℕ) (Δ D_req : ℝ)
    (xRec xSh : α → ℝ) (z : ℝ)
    (hxRec_nn : ∀ e ∈ F, 0 ≤ xRec e) (hxSh_nn : ∀ e ∈ F, 0 ≤ xSh e)
    (hx_sum : ∀ e ∈ F, xRec e + xSh e ≤ 1)
    (hxRec_supp : ∀ e ∈ F, e ∉ F_R → xRec e = 0)
    (hxSh_supp : ∀ e ∈ F, e ∉ F_S → xSh e = 0)
    (hcard_rec : ∑ e ∈ F, xRec e ≤ ((c0 - 1 : ℕ) : ℝ))
    (hz_rec : z ≤ ∑ e ∈ F, gRec e * xRec e)
    (hz_Δ : z ≤ Δ)
    (hcov : D_req ≤ z + ∑ e ∈ F, gSh e * xSh e) :
    -- (1) 3-scalar dual certificate
    (∀ μ lam ν : ℝ, 0 ≤ μ → 0 ≤ lam → lam ≤ 1 → 0 ≤ ν →
      twoPhaseHeteroDual F F_R F_S c gRec gSh c0 Δ D_req μ lam ν
        ≤ ∑ e ∈ F, c e * (xRec e + xSh e)) ∧
    -- (2) Primal domination over `heterogeneous_knapsack_bound`
    ((∀ e ∈ F, 0 ≤ xRec e + xSh e ∧ xRec e + xSh e ≤ 1) ∧
      D_req ≤ ∑ e ∈ F, max (gRec e) (gSh e) * (xRec e + xSh e)) := by
  constructor
  · intro μ lam ν hμ hlam0 hlam1 hν
    unfold twoPhaseHeteroDual
    let σ : α → ℝ := fun e => max 0 (max
      (if e ∈ F_R then μ * lam * gRec e - ν - c e else 0)
      (if e ∈ F_S then μ * gSh e - c e else 0))
    have hterm : ∀ e ∈ F,
        μ * lam * gRec e * xRec e - ν * xRec e + μ * gSh e * xSh e - c e * (xRec e + xSh e)
          ≤ σ e := by
      intro e he
      have hσ0 : 0 ≤ σ e := le_max_left _ _
      have hrec_le : (μ * lam * gRec e - ν - c e) * xRec e ≤ σ e * xRec e := by
        by_cases hR : e ∈ F_R
        · have hle : μ * lam * gRec e - ν - c e ≤ σ e :=
            le_trans (by simp [hR]) (le_trans (le_max_left _ _) (le_max_right _ _))
          exact mul_le_mul_of_nonneg_right hle (hxRec_nn e he)
        · rw [hxRec_supp e he hR, mul_zero, mul_zero]
      have hsh_le : (μ * gSh e - c e) * xSh e ≤ σ e * xSh e := by
        by_cases hS : e ∈ F_S
        · have hle : μ * gSh e - c e ≤ σ e :=
            le_trans (by simp [hS]) (le_trans (le_max_right _ _) (le_max_right _ _))
          exact mul_le_mul_of_nonneg_right hle (hxSh_nn e he)
        · rw [hxSh_supp e he hS, mul_zero, mul_zero]
      have hsum_le : σ e * (xRec e + xSh e) ≤ σ e := by
        nlinarith [hx_sum e he]
      linarith
    have hsum := Finset.sum_le_sum hterm
    have hrew : ∑ e ∈ F, (μ * lam * gRec e * xRec e - ν * xRec e + μ * gSh e * xSh e -
          c e * (xRec e + xSh e))
        = μ * lam * (∑ e ∈ F, gRec e * xRec e) - ν * (∑ e ∈ F, xRec e) +
          μ * (∑ e ∈ F, gSh e * xSh e) - ∑ e ∈ F, c e * (xRec e + xSh e) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hrew] at hsum
    have h1 : lam * z ≤ lam * ∑ e ∈ F, gRec e * xRec e := mul_le_mul_of_nonneg_left hz_rec hlam0
    have h2 : (1 - lam) * z ≤ (1 - lam) * Δ := mul_le_mul_of_nonneg_left hz_Δ (by linarith)
    have h3 : μ * (D_req - (1 - lam) * Δ) ≤ μ * (lam * ∑ e ∈ F, gRec e * xRec e + ∑ e ∈ F, gSh e * xSh e) := by
      refine mul_le_mul_of_nonneg_left ?_ hμ
      linarith
    have h4 : ν * ∑ e ∈ F, xRec e ≤ ν * ((c0 - 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_rec hν
    linarith
  · refine ⟨fun e he => ⟨add_nonneg (hxRec_nn e he) (hxSh_nn e he), hx_sum e he⟩, ?_⟩
    have hle : ∑ e ∈ F, gRec e * xRec e + ∑ e ∈ F, gSh e * xSh e
        ≤ ∑ e ∈ F, max (gRec e) (gSh e) * (xRec e + xSh e) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      have h1 : gRec e * xRec e ≤ max (gRec e) (gSh e) * xRec e :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hxRec_nn e he)
      have h2 : gSh e * xSh e ≤ max (gRec e) (gSh e) * xSh e :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (hxSh_nn e he)
      linarith
    linarith

/-! #### Strict Separation 3: `Fin 6` Twin-Star Graph (Comb Sec 1.2 & 1.3)
    Unit-cost: `twoPhaseBudget ... 2 = 91/480 ≥ 88/480` vs `twoPointMatchBudget ... 2 = 85/480 < 88/480`!
    Heterogeneous-cost `c = (1, 2, 2)`: `twoPhaseHeteroDual = 23/7 > 97/49 = T_LB^{cum,ex}`! -/

section Separation3_TwinStar

/-- Three failed edges of the 6-node Twin-Star: `e0 = {0,3}`, `e1 = {1,4}`, `e2 = {1,5}`. -/
def TS_F : Finset (Sym2 (Fin 6)) := {s(0, 3), s(1, 4), s(1, 5)}

noncomputable def TS_gRec (e : Sym2 (Fin 6)) : ℝ :=
  if e = s(0, 3) then 64 / 480 else 49 / 480

noncomputable def TS_gSh (e : Sym2 (Fin 6)) : ℝ :=
  if e = s(0, 3) then 27 / 480 else 21 / 480

def TS_cost (e : Sym2 (Fin 6)) : ℝ :=
  if e = s(0, 3) then 1 else 2

private lemma sup'_congr_set {α : Type*} {s t : Finset α} (hs : s.Nonempty) (ht : t.Nonempty)
    (f : α → ℝ) (h : s = t) : s.sup' hs f = t.sup' ht f := by
  subst h; rfl

/-- **Strict Separation 3 (`Fin 6` Twin-Star, Unit-Cost & Heterogeneous-Cost)**:
With exact `2^3` ceilings `gRec = (64, 49, 49)/480`, `gSh = (27, 21, 21)/480`,
`Δ = D_req = 88/480`, `c0 = 2`:
1. Paper's exact two-phase budget double-counts `{0, 3}` at `q = 2`:
   `twoPhaseBudget TS_F 2 TS_gRec TS_gSh (88/480) 2 = 91/480 ≥ 88/480` (`N_LB^{2p,ex} = 2`).
2. Our no-double-count two-point budget strictly separates at `q = 2`:
   `twoPointMatchBudget TS_F TS_F 2 TS_gRec TS_gSh (88/480) 2 = 85/480 < 88/480` (`N_LB^{match,2pt,ex} = 3 = N_w^*`).
3. With heterogeneous costs `c = (1, 2, 2)`, instantiating `twoPhaseHeteroDual` at
   `(μ, λ, ν) = (320/7, 1, 8/3)` certifies `T_w^* ≥ 23/7 > 97/49 = T_LB^{cum,ex}` (+66%)! -/
theorem separation3_twin_star :
    let Δ : ℝ := 88 / 480
    -- (1) Paper's exact two-phase bound fails at q = 2
    twoPhaseBudget TS_F 2 TS_gRec TS_gSh Δ 2 = 91 / 480 ∧
    Δ ≤ twoPhaseBudget TS_F 2 TS_gRec TS_gSh Δ 2 ∧
    -- (2) No-double-count two-point bound strictly blocks q = 2
    twoPointMatchBudget TS_F TS_F 2 TS_gRec TS_gSh Δ 2 = 85 / 480 ∧
    twoPointMatchBudget TS_F TS_F 2 TS_gRec TS_gSh Δ 2 < Δ ∧
    -- (3) Heterogeneous 3-scalar dual certifies 23/7 > 97/49
    twoPhaseHeteroDual TS_F TS_F TS_F TS_cost TS_gRec TS_gSh 2 Δ Δ (320 / 7) 1 (8 / 3) = 23 / 7 ∧
    (97 / 49 : ℝ) < twoPhaseHeteroDual TS_F TS_F TS_F TS_cost TS_gRec TS_gSh 2 Δ Δ (320 / 7) 1 (8 / 3) := by
  intro Δ
  have hne01 : (s(0, 3) : Sym2 (Fin 6)) ≠ s(1, 4) := by decide
  have hne02 : (s(0, 3) : Sym2 (Fin 6)) ≠ s(1, 5) := by decide
  have hne12 : (s(1, 4) : Sym2 (Fin 6)) ≠ s(1, 5) := by decide
  -- Helper: evaluate topKSum on the 3-element set TS_F.
  have htop_rec1 : topKSum TS_F TS_gRec 1 = 64 / 480 := by
    have hp : TS_F.powersetCard 1 = {{s(0, 3)}, {s(1, 4)}, {s(1, 5)}} := by decide
    unfold topKSum
    rw [dif_pos (by rw [hp]; simp), sup'_congr_set _ (by simp) _ hp]
    simp only [Finset.sup'_insert, Finset.sup'_singleton, Finset.sum_singleton, TS_gRec,
      ite_true, hne01.symm, hne02.symm, ite_false]
    norm_num
  have htop_rec0 : topKSum TS_F TS_gRec 0 = 0 := by
    have hp : TS_F.powersetCard 0 = {∅} := by decide
    unfold topKSum; rw [dif_pos (by rw [hp]; simp), sup'_congr_set _ (by simp) _ hp]; simp
  have htop_sh1 : topKSum TS_F TS_gSh 1 = 27 / 480 := by
    have hp : TS_F.powersetCard 1 = {{s(0, 3)}, {s(1, 4)}, {s(1, 5)}} := by decide
    unfold topKSum
    rw [dif_pos (by rw [hp]; simp), sup'_congr_set _ (by simp) _ hp]
    simp only [Finset.sup'_insert, Finset.sup'_singleton, Finset.sum_singleton, TS_gSh,
      ite_true, hne01.symm, hne02.symm, ite_false]
    norm_num
  have htop_sh2 : topKSum TS_F TS_gSh 2 = 48 / 480 := by
    have hp : TS_F.powersetCard 2 = {{s(0, 3), s(1, 4)}, {s(0, 3), s(1, 5)}, {s(1, 4), s(1, 5)}} := by decide
    unfold topKSum
    rw [dif_pos (by rw [hp]; simp), sup'_congr_set _ (by simp) _ hp]
    simp only [Finset.sup'_insert, Finset.sup'_singleton, Finset.sum_pair hne01,
      Finset.sum_pair hne02, Finset.sum_pair hne12, TS_gSh, ite_true, hne01.symm, hne02.symm, ite_false]
    norm_num
  -- (1) twoPhaseBudget = 91 / 480
  have h2p : twoPhaseBudget TS_F 2 TS_gRec TS_gSh Δ 2 = 91 / 480 := by
    unfold twoPhaseBudget
    have hr : Finset.range (min 2 (2 - 1) + 1) = {0, 1} := by decide
    rw [sup'_congr_set _ (by simp) _ hr, Finset.sup'_insert (H := by simp), Finset.sup'_singleton]
    simp only [Nat.sub_zero, show (2 - 1 : ℕ) = 1 from rfl,
      htop_rec0, htop_rec1, htop_sh1, htop_sh2, Δ]
    norm_num
  -- (2) twoPointMatchBudget = 85 / 480
  have hdisj0 : disjRolePairs TS_F TS_F 2 0 =
      {(∅, {s(0, 3), s(1, 4)}), (∅, {s(0, 3), s(1, 5)}), (∅, {s(1, 4), s(1, 5)})} := by decide
  have hdisj1 : disjRolePairs TS_F TS_F 2 1 =
      {({s(0, 3)}, {s(1, 4)}), ({s(0, 3)}, {s(1, 5)}),
       ({s(1, 4)}, {s(0, 3)}), ({s(1, 4)}, {s(1, 5)}),
       ({s(1, 5)}, {s(0, 3)}), ({s(1, 5)}, {s(1, 4)})} := by decide
  have hphi_r0_1 : phiDisj TS_F TS_F TS_gRec TS_gSh 1 2 0 = 48 / 480 := by
    unfold phiDisj; rw [dif_pos (by rw [hdisj0]; simp), sup'_congr_set _ (by simp) _ hdisj0]
    simp only [Finset.sup'_insert, Finset.sup'_singleton, Finset.sum_empty, zero_add,
      Finset.sum_pair hne01, Finset.sum_pair hne02, Finset.sum_pair hne12, TS_gSh,
      ite_true, hne01.symm, hne02.symm, ite_false]
    norm_num
  have hphi_r0_0 : phiDisj TS_F TS_F TS_gRec TS_gSh 0 2 0 = 48 / 480 := by
    unfold phiDisj; rw [dif_pos (by rw [hdisj0]; simp), sup'_congr_set _ (by simp) _ hdisj0]
    simp only [Finset.sup'_insert, Finset.sup'_singleton, Finset.sum_empty, zero_add,
      Finset.sum_pair hne01, Finset.sum_pair hne02, Finset.sum_pair hne12, TS_gSh,
      ite_true, hne01.symm, hne02.symm, ite_false]
    norm_num
  have hphi_r1_1 : phiDisj TS_F TS_F TS_gRec TS_gSh 1 2 1 = 85 / 480 := by
    unfold phiDisj; rw [dif_pos (by rw [hdisj1]; simp), sup'_congr_set _ (by simp) _ hdisj1]
    simp only [Finset.sup'_insert, Finset.sup'_singleton, Finset.sum_singleton, one_mul,
      TS_gRec, TS_gSh, ite_true, hne01.symm, hne02.symm, ite_false]
    norm_num
  have hphi_r1_0 : phiDisj TS_F TS_F TS_gRec TS_gSh 0 2 1 = 27 / 480 := by
    unfold phiDisj; rw [dif_pos (by rw [hdisj1]; simp), sup'_congr_set _ (by simp) _ hdisj1]
    simp only [Finset.sup'_insert, Finset.sup'_singleton, Finset.sum_singleton, zero_mul, zero_add,
      TS_gSh, ite_true, hne01.symm, hne02.symm, ite_false]
    norm_num
  have h2pt : twoPointMatchBudget TS_F TS_F 2 TS_gRec TS_gSh Δ 2 = 85 / 480 := by
    unfold twoPointMatchBudget
    have hr : Finset.range (min 2 (2 - 1) + 1) = {0, 1} := by decide
    rw [sup'_congr_set _ (by simp) _ hr, Finset.sup'_insert (H := by simp), Finset.sup'_singleton]
    unfold twoPointMatchBudgetAt
    rw [if_pos (by rw [hdisj0]; simp), if_pos (by rw [hdisj1]; simp),
      hphi_r0_1, hphi_r0_0, hphi_r1_1, hphi_r1_0]
    norm_num [Δ]
  -- (3) Heterogeneous 3-scalar dual at (320/7, 1, 8/3) equals 23/7 > 97/49
  have hhet : twoPhaseHeteroDual TS_F TS_F TS_F TS_cost TS_gRec TS_gSh 2 Δ Δ (320 / 7) 1 (8 / 3) = 23 / 7 := by
    unfold twoPhaseHeteroDual
    have hsum : ∑ e ∈ TS_F, max (0 : ℝ) (max
        (if e ∈ TS_F then 320 / 7 * 1 * TS_gRec e - 8 / 3 - TS_cost e else 0)
        (if e ∈ TS_F then 320 / 7 * TS_gSh e - TS_cost e else 0)) = 17 / 7 := by
      simp only [TS_F, Finset.sum_insert (show s(0, 3) ∉ ({s(1, 4), s(1, 5)} : Finset (Sym2 (Fin 6))) by decide),
        Finset.sum_pair hne12, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ite_true,
        TS_gRec, TS_gSh, TS_cost, hne01.symm, hne02.symm, ite_false]
      norm_num
    rw [hsum]; norm_num [Δ]
  refine ⟨h2p, by rw [h2p]; norm_num [Δ], h2pt, by rw [h2pt]; norm_num [Δ], hhet, by rw [hhet]; norm_num⟩

end Separation3_TwinStar

end Block3_DisjointRole

/-! ============================================================================
    BLOCK 4: Combinatorial Direction B — General Initial-Component Merge Convexity
             (Generalizing `thm:tree_tight` to arbitrary disconnected `G_0`)
    ============================================================================ -/

section Block4_MergeConvexity

/-- Intra-block ordered pairwise product sum `∑_{a < b in I} μ_a μ_b`. -/
def blockPairSum {c0 : ℕ} (μ : Fin c0 → ℝ) (I : Finset (Fin c0)) : ℝ :=
  ∑ a ∈ I, ∑ b ∈ I, if a < b then μ a * μ b else 0

/-- Exact quadratic identity `2 * ∑_{a < b in I} μ_a μ_b = (∑_I μ)^2 - ∑_I μ^2`. -/
lemma two_mul_blockPairSum {c0 : ℕ} (μ : Fin c0 → ℝ) (I : Finset (Fin c0)) :
    2 * blockPairSum μ I = (∑ a ∈ I, μ a) ^ 2 - ∑ a ∈ I, (μ a) ^ 2 := by
  have hsq : (∑ a ∈ I, μ a) ^ 2 = ∑ a ∈ I, ∑ b ∈ I, μ a * μ b := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have hsplit : ∀ a ∈ I, ∑ b ∈ I, μ a * μ b
      = (∑ b ∈ I, if a < b then μ a * μ b else 0) +
        (∑ b ∈ I, if b < a then μ a * μ b else 0) + (μ a) ^ 2 := by
    intro a ha
    have hdiag : (μ a) ^ 2 = ∑ b ∈ I, if a = b then μ a * μ b else 0 := by
      rw [Finset.sum_ite_eq I a (fun b => μ a * μ b), ite_eq_left_iff.mpr (fun h => (h ha).elim), sq]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have h1 : ¬ (b < a) := not_lt.mpr (le_of_lt hlt)
      have h2 : a ≠ b := ne_of_lt hlt
      simp [hlt, h1, h2]
    · simp
    · have h1 : ¬ (a < b) := not_lt.mpr (le_of_lt hgt)
      have h2 : a ≠ b := ne_of_gt hgt
      simp [hgt, h1, h2]
  have hsymm : ∑ a ∈ I, ∑ b ∈ I, (if b < a then μ a * μ b else 0) = blockPairSum μ I := by
    unfold blockPairSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [hsq, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, hsymm]
  unfold blockPairSum
  ring

/-- Step 1 (Whole-Subset Consolidation Induction — patched `#17` proof):
Every partition `B : Fin k → Finset (Fin c0)` into `k` nonempty disjoint blocks covering `Fin c0`
can be consolidated into a partition `B'` with at most ONE non-singleton block (`|B' j| ≥ 2`)
without decreasing `Φ(B) = ∑ j, (∑ a ∈ B j, μ a)^2` (terminates unconditionally even if `μ_a = 0`). -/
lemma partition_consolidate_sq {c0 k : ℕ} (μ : Fin c0 → ℝ) (hμ_nn : ∀ a, 0 ≤ μ a) :
    ∀ (m : ℕ) (B : Fin k → Finset (Fin c0)),
      (∀ j, (B j).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (Finset.univ.biUnion B = Finset.univ) →
      (Finset.univ.filter (fun j : Fin k => 2 ≤ (B j).card)).card ≤ m →
      ∃ B' : Fin k → Finset (Fin c0),
        (∀ j, (B' j).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (B' i) (B' j)) ∧
        (Finset.univ.biUnion B' = Finset.univ) ∧
        (Finset.univ.filter (fun j : Fin k => 2 ≤ (B' j).card)).card ≤ 1 ∧
        ∑ j : Fin k, (∑ a ∈ B j, μ a) ^ 2 ≤ ∑ j : Fin k, (∑ a ∈ B' j, μ a) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro B hne hdisj hcov hm
    exact ⟨B, hne, hdisj, hcov, by omega, le_rfl⟩
  | succ m ih =>
    intro B hne hdisj hcov hm
    set big := Finset.univ.filter (fun j : Fin k => 2 ≤ (B j).card)
    by_cases hle1 : big.card ≤ 1
    · exact ⟨B, hne, hdisj, hcov, hle1, le_rfl⟩
    · -- At least 2 non-singleton blocks: pick distinct `p0, q0 ∈ big`, orient `M p ≥ M q`.
      have hgt1 : 1 < big.card := by omega
      obtain ⟨p0, hp0, q0, hq0, hpq0⟩ := Finset.one_lt_card.mp hgt1
      have horient : ∃ p q : Fin k, p ∈ big ∧ q ∈ big ∧ p ≠ q ∧
          ∑ a ∈ B q, μ a ≤ ∑ a ∈ B p, μ a := by
        rcases le_total (∑ a ∈ B q0, μ a) (∑ a ∈ B p0, μ a) with h | h
        · exact ⟨p0, q0, hp0, hq0, hpq0, h⟩
        · exact ⟨q0, p0, hq0, hp0, hpq0.symm, h⟩
      obtain ⟨p, q, hp_big, hq_big, hpq, hMp_ge⟩ := horient
      have hp_card : 2 ≤ (B p).card := (Finset.mem_filter.mp hp_big).2
      have hq_card : 2 ≤ (B q).card := (Finset.mem_filter.mp hq_big).2
      obtain ⟨b, hb⟩ := hne q
      let S := (B q).erase b
      let B1 : Fin k → Finset (Fin c0) := fun j =>
        if j = p then B p ∪ S else if j = q then {b} else B j
      have hB1_p : B1 p = B p ∪ S := by simp [B1]
      have hB1_q : B1 q = {b} := by simp [B1, hpq.symm]
      have hB1_other : ∀ j, j ≠ p → j ≠ q → B1 j = B j := fun j h1 h2 => by simp [B1, h1, h2]
      have hBp_disj_S : Disjoint (B p) S := (hdisj p q hpq).mono_right (Finset.erase_subset b (B q))
      have hB1_ne : ∀ j, (B1 j).Nonempty := by
        intro j
        by_cases h1 : j = p
        · rw [h1, hB1_p]; exact (hne p).mono Finset.subset_union_left
        · by_cases h2 : j = q
          · rw [h2, hB1_q]; exact Finset.singleton_nonempty b
          · rw [hB1_other j h1 h2]; exact hne j
      have hB1_disj : ∀ i j, i ≠ j → Disjoint (B1 i) (B1 j) := by
        intro i j hij
        by_cases hi1 : i = p
        · rw [hi1, hB1_p]
          by_cases hj2 : j = q
          · rw [hj2, hB1_q, Finset.disjoint_union_left]
            exact ⟨(hdisj p q hpq).mono_right (Finset.singleton_subset_iff.mpr hb),
              Finset.disjoint_singleton_right.mpr (Finset.notMem_erase b (B q))⟩
          · rw [hB1_other j (fun h => hij (hi1.trans h.symm)) hj2, Finset.disjoint_union_left]
            exact ⟨hdisj p j (fun h => hij (hi1.trans h)),
              (hdisj q j (fun h => hj2 h.symm)).mono_left (Finset.erase_subset b (B q))⟩
        · by_cases hi2 : i = q
          · rw [hi2, hB1_q]
            by_cases hj1 : j = p
            · rw [hj1, hB1_p, Finset.disjoint_union_right]
              exact ⟨(hdisj q p hpq.symm).mono_left (Finset.singleton_subset_iff.mpr hb),
                Finset.disjoint_singleton_left.mpr (Finset.notMem_erase b (B q))⟩
            · rw [hB1_other j hj1 (fun h => hij (hi2.trans h.symm))]
              exact (hdisj q j (fun h => hij (hi2.trans h))).mono_left (Finset.singleton_subset_iff.mpr hb)
          · rw [hB1_other i hi1 hi2]
            by_cases hj1 : j = p
            · rw [hj1, hB1_p, Finset.disjoint_union_right]
              exact ⟨hdisj i p (fun h => hi1 h), (hdisj i q hi2).mono_right (Finset.erase_subset b (B q))⟩
            · by_cases hj2 : j = q
              · rw [hj2, hB1_q]
                exact (hdisj i q hi2).mono_right (Finset.singleton_subset_iff.mpr hb)
              · rw [hB1_other j hj1 hj2]; exact hdisj i j hij
      have hB1_cov : Finset.univ.biUnion B1 = Finset.univ := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        have hx : x ∈ Finset.univ.biUnion B := by rw [hcov]; exact Finset.mem_univ x
        rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
        by_cases h1 : j = p
        · rw [h1] at hxj; exact ⟨p, by rw [hB1_p]; exact Finset.mem_union_left S hxj⟩
        · by_cases h2 : j = q
          · rw [h2] at hxj
            by_cases hxb : x = b
            · exact ⟨q, by rw [hB1_q, hxb]; simp⟩
            · exact ⟨p, by rw [hB1_p]; exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxb, hxj⟩)⟩
          · exact ⟨j, by rw [hB1_other j h1 h2]; exact hxj⟩
      -- Non-singleton count drops by exactly 1:
      have hbig1_sub : Finset.univ.filter (fun j : Fin k => 2 ≤ (B1 j).card) ⊆ big.erase q := by
        intro j hj
        have hj2 : 2 ≤ (B1 j).card := (Finset.mem_filter.mp hj).2
        have hj_ne_q : j ≠ q := by
          intro h; rw [h, hB1_q, Finset.card_singleton] at hj2; omega
        refine Finset.mem_erase.mpr ⟨hj_ne_q, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
        by_cases hj1 : j = p
        · rw [hj1]; exact hp_card
        · rwa [hB1_other j hj1 hj_ne_q] at hj2
      have hbig1_le : (Finset.univ.filter (fun j : Fin k => 2 ≤ (B1 j).card)).card ≤ m := by
        have h1 := Finset.card_le_card hbig1_sub
        rw [Finset.card_erase_of_mem hq_big] at h1
        omega
      -- Objective `Φ(B1) ≥ Φ(B)`:
      have hphi_le : ∑ j : Fin k, (∑ a ∈ B j, μ a) ^ 2 ≤ ∑ j : Fin k, (∑ a ∈ B1 j, μ a) ^ 2 := by
        have hsum_split : ∀ (f : Fin k → ℝ),
            ∑ j : Fin k, f j = f p + f q + ∑ j ∈ (Finset.univ.erase p).erase q, f j := by
          intro f
          rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p)]
          have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase p) f hq_mem]; ring
        rw [hsum_split (fun j => (∑ a ∈ B j, μ a) ^ 2),
          hsum_split (fun j => (∑ a ∈ B1 j, μ a) ^ 2)]
        have hrest : ∑ j ∈ (Finset.univ.erase p).erase q, (∑ a ∈ B j, μ a) ^ 2
            = ∑ j ∈ (Finset.univ.erase p).erase q, (∑ a ∈ B1 j, μ a) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_ne_q : j ≠ q := (Finset.mem_erase.mp hj).1
          have hj_ne_p : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          rw [hB1_other j hj_ne_p hj_ne_q]
        rw [hrest, hB1_p, hB1_q, Finset.sum_union hBp_disj_S, Finset.sum_singleton]
        have hMq_eq : ∑ a ∈ B q, μ a = μ b + ∑ a ∈ S, μ a :=
          (Finset.add_sum_erase (B q) μ hb).symm
        have hMs_nn : 0 ≤ ∑ a ∈ S, μ a := Finset.sum_nonneg fun a _ => hμ_nn a
        set Mp := ∑ a ∈ B p, μ a
        set Mq := ∑ a ∈ B q, μ a
        set Ms := ∑ a ∈ S, μ a
        have hdiff : (Mp + Ms) ^ 2 + (μ b) ^ 2 - (Mp ^ 2 + Mq ^ 2) = 2 * Ms * (Mp - Mq + Ms) := by
          rw [hMq_eq]; ring
        nlinarith
      obtain ⟨B', h1, h2, h3, h4, h5⟩ := ih B1 hB1_ne hB1_disj hB1_cov hbig1_le
      exact ⟨B', h1, h2, h3, h4, le_trans hphi_le h5⟩

/-- Step 2 (Top-`s` Rearrangement): for nonincreasing `μ ≥ 0`, `blockPairSum μ I` over any
`s`-element subset `I ⊆ Fin c0` is maximized by the top-`s` prefix `{a : Fin c0 | a.val < s}`. -/
lemma blockPairSum_le_top {c0 : ℕ} (μ : Fin c0 → ℝ) (hμ_nn : ∀ a, 0 ≤ μ a) (hμ_anti : Antitone μ)
    (s : ℕ) (hs : s ≤ c0) :
    ∀ (d : ℕ) (I : Finset (Fin c0)),
      I.card = s →
      (I \ Finset.univ.filter (fun a : Fin c0 => a.val < s)).card ≤ d →
      blockPairSum μ I ≤ blockPairSum μ (Finset.univ.filter (fun a : Fin c0 => a.val < s)) := by
  set Itop : Finset (Fin c0) := Finset.univ.filter (fun a : Fin c0 => a.val < s)
  have hItop_card : Itop.card = s := by
    have hbij : Itop = (Finset.range s).attach.image
        (fun i => (⟨i.1, lt_of_lt_of_le (Finset.mem_range.mp i.2) hs⟩ : Fin c0)) := by
      ext a
      simp only [Itop, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro ha; exact ⟨a.val, ha, Fin.ext rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  intro d
  induction d with
  | zero =>
    intro I hIcard hd
    have hempty : I \ Itop = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    have hsub : I ⊆ Itop := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have heq : I = Itop := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq]
  | succ d ih =>
    intro I hIcard hd
    by_cases h0 : (I \ Itop).card = 0
    · exact ih I hIcard (by omega)
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      rcases Finset.mem_sdiff.mp hx with ⟨hxI, hx_not_top⟩
      have hnot_sub : ¬ (Itop ⊆ I) := by
        intro hsub
        have heq : Itop = I := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hx_not_top (heq ▸ hxI)
      obtain ⟨y, hy_top, hy_not_I⟩ := Finset.not_subset.mp hnot_sub
      have hy_lt : y.val < s := (Finset.mem_filter.mp hy_top).2
      have hx_ge : s ≤ x.val := by
        by_contra hlt; push Not at hlt
        exact hx_not_top (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
      have hμ_le : μ x ≤ μ y := hμ_anti (show y ≤ x by exact Fin.le_def.mpr (by omega))
      have hne_yx : y ≠ x := fun h => hy_not_I (h ▸ hxI)
      let I1 := insert y (I.erase x)
      have hy_not_er : y ∉ I.erase x := fun h => hy_not_I (Finset.mem_of_mem_erase h)
      have hI1_card : I1.card = s := by
        rw [Finset.card_insert_of_notMem hy_not_er, Finset.card_erase_of_mem hxI]
        have hxpos : 0 < I.card := Finset.card_pos.mpr ⟨x, hxI⟩
        omega
      have hsdiff_sub : I1 \ Itop ⊆ (I \ Itop).erase x := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzI1, hz_ntop⟩
        rcases Finset.mem_insert.mp hzI1 with rfl | hz_er
        · exact False.elim (hz_ntop hy_top)
        · rcases Finset.mem_erase.mp hz_er with ⟨hzx, hzI⟩
          exact Finset.mem_erase.mpr ⟨hzx, Finset.mem_sdiff.mpr ⟨hzI, hz_ntop⟩⟩
      have hd1 : (I1 \ Itop).card ≤ d := by
        have h1 := Finset.card_le_card hsdiff_sub
        rw [Finset.card_erase_of_mem hx] at h1
        omega
      have hinc : blockPairSum μ I ≤ blockPairSum μ I1 := by
        have h2I := two_mul_blockPairSum μ I
        have h2I1 := two_mul_blockPairSum μ I1
        have hsum_I : ∑ a ∈ I, μ a = μ x + ∑ a ∈ I.erase x, μ a :=
          (Finset.add_sum_erase I μ hxI).symm
        have hsq_I : ∑ a ∈ I, (μ a) ^ 2 = (μ x) ^ 2 + ∑ a ∈ I.erase x, (μ a) ^ 2 :=
          (Finset.add_sum_erase I (fun a => (μ a) ^ 2) hxI).symm
        have hsum_I1 : ∑ a ∈ I1, μ a = μ y + ∑ a ∈ I.erase x, μ a :=
          Finset.sum_insert hy_not_er
        have hsq_I1 : ∑ a ∈ I1, (μ a) ^ 2 = (μ y) ^ 2 + ∑ a ∈ I.erase x, (μ a) ^ 2 :=
          Finset.sum_insert hy_not_er
        have hrest_nn : 0 ≤ ∑ a ∈ I.erase x, μ a := Finset.sum_nonneg fun a _ => hμ_nn a
        set Mrest := ∑ a ∈ I.erase x, μ a
        set S2rest := ∑ a ∈ I.erase x, (μ a) ^ 2
        have hdiff : 2 * blockPairSum μ I1 - 2 * blockPairSum μ I = 2 * (μ y - μ x) * Mrest := by
          rw [h2I1, h2I, hsum_I1, hsq_I1, hsum_I, hsq_I]; ring
        nlinarith
      exact le_trans hinc (ih I1 hI1_card hd1)

/-- **Theorem 2a (General Initial-Component Merge Convexity — Generalizing `thm:tree_tight`)**:
For ANY partition `B : Fin (c0 - r) → Finset (Fin c0)` of `c0` initial components into `c0 - r`
nonempty super-components (`r < c0`), nonincreasing component weights `μ : Fin c0 → ℝ≥0`,
scale `Z > 0`, and cross-component weights `W a b ≤ μ a * μ b / Z`:
`∑ j, ∑_{a < b in B j} W a b ≤ (1 / Z) * ∑_{a < b < r + 1} μ a * μ b`. -/
theorem general_merge_convexity_prod
    {c0 r : ℕ} (hr : r < c0)
    (μ : Fin c0 → ℝ) (hμ_nn : ∀ a, 0 ≤ μ a) (hμ_anti : Antitone μ)
    {Z : ℝ} (hZ : 0 < Z)
    (W : Fin c0 → Fin c0 → ℝ) (hW_le : ∀ a b, a < b → W a b ≤ μ a * μ b / Z)
    (B : Fin (c0 - r) → Finset (Fin c0))
    (hne : ∀ j, (B j).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hcov : Finset.univ.biUnion B = Finset.univ) :
    ∑ j : Fin (c0 - r), (∑ a ∈ B j, ∑ b ∈ B j, if a < b then W a b else 0)
      ≤ (1 / Z) * blockPairSum μ (Finset.univ.filter (fun a : Fin c0 => a.val < r + 1)) := by
  have h1 : ∑ j : Fin (c0 - r), (∑ a ∈ B j, ∑ b ∈ B j, if a < b then W a b else 0)
      ≤ (1 / Z) * ∑ j : Fin (c0 - r), blockPairSum μ (B j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold blockPairSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with hab
    · have h := hW_le a b hab
      rw [one_div_mul_eq_div]; exact h
    · simp
  -- Step 1: consolidate `B` into `B'` with at most 1 non-singleton block.
  obtain ⟨B', hne', hdisj', hcov', hbig', hphi_le⟩ :=
    partition_consolidate_sq μ hμ_nn (c0 - r) B hne hdisj hcov
      (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp))
  have hsum_sq_eq : ∀ (P : Fin (c0 - r) → Finset (Fin c0)),
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      (Finset.univ.biUnion P = Finset.univ) →
      2 * ∑ j : Fin (c0 - r), blockPairSum μ (P j)
        = (∑ j : Fin (c0 - r), (∑ a ∈ P j, μ a) ^ 2) - ∑ a : Fin c0, (μ a) ^ 2 := by
    intro P hPd hPc
    rw [Finset.mul_sum]
    have hterms : ∑ j : Fin (c0 - r), 2 * blockPairSum μ (P j)
        = (∑ j : Fin (c0 - r), (∑ a ∈ P j, μ a) ^ 2) - ∑ j : Fin (c0 - r), ∑ a ∈ P j, (μ a) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => two_mul_blockPairSum μ (P j)
    rw [hterms]
    have hbiU : ∑ j : Fin (c0 - r), ∑ a ∈ P j, (μ a) ^ 2 = ∑ a : Fin c0, (μ a) ^ 2 := by
      rw [← Finset.sum_biUnion (fun i _ j _ hij => hPd i j hij), hPc]
    rw [hbiU]
  have hB_le_B' : ∑ j : Fin (c0 - r), blockPairSum μ (B j)
      ≤ ∑ j : Fin (c0 - r), blockPairSum μ (B' j) := by
    have e1 := hsum_sq_eq B hdisj hcov
    have e2 := hsum_sq_eq B' hdisj' hcov'
    linarith
  -- Step 2: evaluate `B'` (either all singletons or exactly 1 block of size `r + 1`).
  have hcard_tot : ∑ j : Fin (c0 - r), (B' j).card = c0 := by
    have hpd : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (c0 - r))) : Set (Fin (c0 - r))) B' :=
      fun i _ j _ hij => hdisj' i j hij
    have h1 : (Finset.univ.biUnion B').card = ∑ j : Fin (c0 - r), (B' j).card :=
      Finset.card_biUnion hpd
    rw [hcov', Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hsingle_zero : ∀ I : Finset (Fin c0), I.card ≤ 1 → blockPairSum μ I = 0 := by
    intro I hI
    unfold blockPairSum
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    have heq : a = b := Finset.card_le_one.mp hI a ha b hb
    subst heq; simp
  have hB'_le_top : ∑ j : Fin (c0 - r), blockPairSum μ (B' j)
      ≤ blockPairSum μ (Finset.univ.filter (fun a : Fin c0 => a.val < r + 1)) := by
    set big' := Finset.univ.filter (fun j : Fin (c0 - r) => 2 ≤ (B' j).card)
    rcases Nat.eq_zero_or_pos big'.card with h0 | hpos
    · have hall : ∀ j : Fin (c0 - r), blockPairSum μ (B' j) = 0 := by
        intro j
        apply hsingle_zero
        by_contra hge; push Not at hge
        have hmem : j ∈ big' := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩
        have hpos' : 0 < big'.card := Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      rw [Finset.sum_eq_zero fun j _ => hall j]
      unfold blockPairSum
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
      split_ifs
      · exact mul_nonneg (hμ_nn a) (hμ_nn b)
      · exact le_rfl
    · have hcard1 : big'.card = 1 := by omega
      obtain ⟨j0, hj0_eq⟩ := Finset.card_eq_one.mp hcard1
      have hother_one : ∀ j : Fin (c0 - r), j ≠ j0 → (B' j).card = 1 := by
        intro j hne_j
        have hnot : j ∉ big' := by rw [hj0_eq]; simp [hne_j]
        have hle1 : (B' j).card < 2 := by
          by_contra hge; push Not at hge
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩)
        have hge1 : 1 ≤ (B' j).card := Finset.card_pos.mpr (hne' j)
        omega
      have hj0_card : (B' j0).card = r + 1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => (B' j).card) (Finset.mem_univ j0)] at hcard_tot
        have hrest : ∑ j ∈ Finset.univ.erase j0, (B' j).card = c0 - r - 1 := by
          rw [Finset.sum_congr rfl fun j hj => hother_one j (Finset.mem_erase.mp hj).1,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      have hsum_eq_j0 : ∑ j : Fin (c0 - r), blockPairSum μ (B' j) = blockPairSum μ (B' j0) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => blockPairSum μ (B' j)) (Finset.mem_univ j0)]
        have hrest0 : ∑ j ∈ Finset.univ.erase j0, blockPairSum μ (B' j) = 0 :=
          Finset.sum_eq_zero fun j hj =>
            hsingle_zero (B' j) (by rw [hother_one j (Finset.mem_erase.mp hj).1])
        linarith
      rw [hsum_eq_j0]
      exact blockPairSum_le_top μ hμ_nn hμ_anti (r + 1) (by omega)
        (B' j0 \ Finset.univ.filter (fun a : Fin c0 => a.val < r + 1)).card (B' j0) hj0_card le_rfl
  exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans hB_le_B' hB'_le_top) (by positivity))

end Block4_MergeConvexity

/-! ============================================================================
    BLOCK 5: Combinatorial Direction C — Contraction-Forest Invariant,
             Parallel-Class Rank Cut, & Reconnection-Gated Shortcuts
    ============================================================================ -/

section Block5_ContractionForest

/-- Reachability update under adding a single edge `{u, v}`. -/
lemma reachable_addEdge_iff {α : Type*} (G : SimpleGraph α) (u v x y : α) :
    (addEdge G u v).Reachable x y ↔
      G.Reachable x y ∨ (G.Reachable x u ∧ G.Reachable v y) ∨ (G.Reachable x v ∧ G.Reachable u y) := by
  classical
  have hle : G ≤ addEdge G u v := le_addEdge G u v
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab q ih =>
      rcases hab with hG | ⟨heq, _⟩
      · have h1 : G.Reachable a b := hG.reachable
        rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inl (h1.trans h)
        · exact Or.inr (Or.inl ⟨h1.trans h2, h3⟩)
        · exact Or.inr (Or.inr ⟨h1.trans h2, h3⟩)
      · have hpair : s(a, b) = s(u, v) := heq
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨_, h3⟩ | ⟨_, h3⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h3⟩)
          · exact Or.inl h3
        · rcases ih with h | ⟨_, h3⟩ | ⟨_, h3⟩
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
          · exact Or.inl h3
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h3⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono hle
    · by_cases huv : u = v
      · subst huv; exact (h1.trans h2).mono hle
      · have hadj : (addEdge G u v).Adj u v := Or.inr ⟨Set.mem_singleton _, huv⟩
        exact (h1.mono hle).trans (hadj.reachable.trans (h2.mono hle))
    · by_cases huv : u = v
      · subst huv; exact (h1.trans h2).mono hle
      · have hadj : (addEdge G u v).Adj v u := Or.inr ⟨by simp [Sym2.eq_swap], Ne.symm huv⟩
        exact (h1.mono hle).trans (hadj.reachable.trans (h2.mono hle))

/-- Walk avoiding edge `s(a, b)` in `addEdge H a b` yields reachability in `H`. -/
lemma reachable_of_not_mem_edges_addEdge {α : Type*} (H : SimpleGraph α) {a b x y : α}
    (p : (addEdge H a b).Walk x y) (hnot : s(a, b) ∉ p.edges) :
    H.Reachable x y := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v z huv q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hH : H.Adj u v := by
      rcases huv with h | ⟨heq, _⟩
      · exact h
      · exact False.elim (hnot.1 heq.symm)
    exact hH.reachable.trans (ih hnot.2)

/-- Trail using edge `s(a, b)` in `addEdge H a b` connects its endpoints to `{a, b}` in `H`. -/
lemma endpoints_reachable_of_mem_edges_addEdge {α : Type*} (H : SimpleGraph α) {a b x y : α}
    (p : (addEdge H a b).Walk x y) (hnodup : p.edges.Nodup) (hmem : s(a, b) ∈ p.edges) :
    (H.Reachable x a ∧ H.Reachable b y) ∨ (H.Reachable x b ∧ H.Reachable a y) := by
  induction p with
  | nil => simp at hmem
  | @cons u v z huv q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup hmem
    by_cases heq : s(a, b) = s(u, v)
    · have hnot : s(a, b) ∉ q.edges := by rw [heq]; exact hnodup.1
      have hqz : H.Reachable v z := reachable_of_not_mem_edges_addEdge H q hnot
      rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hqz⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hqz⟩
    · have hH : H.Adj u v := by
        rcases huv with h | ⟨h1, _⟩
        · exact h
        · exact False.elim (heq h1.symm)
      have hqmem : s(a, b) ∈ q.edges := hmem.resolve_left heq
      rcases ih hnodup.2 hqmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hH.reachable.trans h1, h2⟩
      · exact Or.inr ⟨hH.reachable.trans h1, h2⟩

/-- Adding an edge between two non-reachable vertices preserves acyclicity (`IsAcyclic`). -/
lemma isAcyclic_addEdge_of_not_reachable {α : Type*} (H : SimpleGraph α) {a b : α}
    (hacyc : H.IsAcyclic) (hnot : ¬ H.Reachable a b) :
    (addEdge H a b).IsAcyclic := by
  intro v c hc
  by_cases hmem : s(a, b) ∈ c.edges
  · have hnodup : c.edges.Nodup := hc.isTrail.edges_nodup
    rcases endpoints_reachable_of_mem_edges_addEdge H c hnodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot (h1.symm.trans h2.symm)
    · exact hnot (h2.trans h1)
  · -- Lift `c` to a cycle in `H`!
    have hlift : ∀ {x y : α} (p : (addEdge H a b).Walk x y), s(a, b) ∉ p.edges →
        ∃ p' : H.Walk x y, p'.support = p.support ∧ p'.edges = p.edges := by
      intro x y p hp
      induction p with
      | nil => exact ⟨.nil, rfl, rfl⟩
      | @cons u w z huw q ih =>
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hp
        have hH : H.Adj u w := by
          rcases huw with h | ⟨h1, _⟩
          · exact h
          · exact False.elim (hp.1 h1.symm)
        obtain ⟨q', hqs, hqe⟩ := ih hp.2
        exact ⟨.cons hH q', by simp [hqs], by simp [hqe]⟩
    obtain ⟨c', hcs, hce⟩ := hlift c hmem
    have hc'_cyc : c'.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [hce]; exact hc.isTrail.edges_nodup
      · intro hnil
        have hlen : c'.length = 0 := by rw [hnil]; rfl
        have hclen : c.length = 0 := by
          have := congrArg List.length hcs
          simp [SimpleGraph.Walk.length_support] at this
          omega
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at hclen
      · have htail : c'.support.tail = c.support.tail := congrArg List.tail hcs
        rw [htail]; exact hc.support_nodup
    exact hacyc c' hc'_cyc

/-- Contracted simple graph `K_m` on `(G 0).ConnectedComponent` built recursively from
the reconnection steps up to step `m`. -/
noncomputable def contractedGraph (G : ℕ → SimpleGraph V) (u_e v_e : ℕ → V) :
    ℕ → SimpleGraph (G 0).ConnectedComponent
  | 0 => ⊥
  | m + 1 =>
    if (G m).edist (u_e m) (v_e m) = ⊤ then
      addEdge (contractedGraph G u_e v_e m)
        ((G 0).connectedComponentMk (u_e m)) ((G 0).connectedComponentMk (v_e m))
    else contractedGraph G u_e v_e m

/-- **Theorem 3a(1) & 3a(4) (Contraction-Forest Invariant & Parallel-Class Rank Cut)**:
Along ANY single-edge restoration schedule `G_0, ..., G_q`, letting
`R m = {ℓ < m : (G ℓ).edist (u_e ℓ) (v_e ℓ) = ⊤}` and `κ x = (G 0).connectedComponentMk x`:
1. Component equivalence: `(G m).Reachable x y ↔ (K m).Reachable (κ x) (κ y)`.
2. Acyclicity: `(K m).IsAcyclic` (reconnection edges form a forest in `M_0 = G^H / G_0`).
3. No self-loops and no parallel edges: every `ℓ ∈ R m` has `κ (u_e ℓ) ≠ κ (v_e ℓ)`,
   and distinct `ℓ₁, ℓ₂ ∈ R m` have `s(κ (u_e ℓ₁), κ (v_e ℓ₁)) ≠ s(κ (u_e ℓ₂), κ (v_e ℓ₂))`.
4. Parallel-class rank cut: for every `a, b : (G 0).ConnectedComponent`,
   `((R m).filter (fun ℓ => s(κ (u_e ℓ), κ (v_e ℓ)) = s(a, b))).card ≤ 1`. -/
theorem contraction_forest_invariant
    {q : ℕ} (G : ℕ → SimpleGraph V) (u_e v_e : ℕ → V)
    (hstep : ∀ ℓ < q, G (ℓ + 1) = addEdge (G ℓ) (u_e ℓ) (v_e ℓ)) :
    letI := Classical.decEq (G 0).ConnectedComponent
    let κ : V → (G 0).ConnectedComponent := (G 0).connectedComponentMk
    let K := contractedGraph G u_e v_e
    let R : ℕ → Finset ℕ := fun m => (Finset.range m).filter fun ℓ => (G ℓ).edist (u_e ℓ) (v_e ℓ) = ⊤
    ∀ m ≤ q,
      (∀ x y : V, (G m).Reachable x y ↔ (K m).Reachable (κ x) (κ y)) ∧
      (K m).IsAcyclic ∧
      (∀ ℓ ∈ R m, κ (u_e ℓ) ≠ κ (v_e ℓ) ∧ (K m).Adj (κ (u_e ℓ)) (κ (v_e ℓ))) ∧
      (∀ ℓ₁ ∈ R m, ∀ ℓ₂ ∈ R m, s(κ (u_e ℓ₁), κ (v_e ℓ₁)) = s(κ (u_e ℓ₂), κ (v_e ℓ₂)) → ℓ₁ = ℓ₂) ∧
      (∀ a b : (G 0).ConnectedComponent,
        ((R m).filter (fun ℓ => s(κ (u_e ℓ), κ (v_e ℓ)) = s(a, b))).card ≤ 1) := by
  classical
  intro κ K R m hm
  have hmain : ∀ n ≤ q,
      (∀ x y : V, (G n).Reachable x y ↔ (K n).Reachable (κ x) (κ y)) ∧
      (K n).IsAcyclic ∧
      (∀ ℓ ∈ R n, κ (u_e ℓ) ≠ κ (v_e ℓ) ∧ (K n).Adj (κ (u_e ℓ)) (κ (v_e ℓ))) ∧
      (∀ ℓ₁ ∈ R n, ∀ ℓ₂ ∈ R n, s(κ (u_e ℓ₁), κ (v_e ℓ₁)) = s(κ (u_e ℓ₂), κ (v_e ℓ₂)) → ℓ₁ = ℓ₂) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨fun x y => ?_, ?_, by simp [R], by simp [R]⟩
      · simp only [K, contractedGraph, SimpleGraph.reachable_bot]
        exact SimpleGraph.ConnectedComponent.eq.symm
      · intro v c hc
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons h _ => exact h
    | succ k ih =>
      have hk_lt : k < q := Nat.lt_of_succ_le hn
      obtain ⟨heq_k, hacyc_k, hadj_k, hinj_k⟩ := ih (Nat.le_of_lt hk_lt)
      by_cases htop : (G k).edist (u_e k) (v_e k) = ⊤
      · have hK_succ : K (k + 1) = addEdge (K k) (κ (u_e k)) (κ (v_e k)) := by
          dsimp only [K, contractedGraph]; rw [if_pos htop]
        have hnot_G : ¬ (G k).Reachable (u_e k) (v_e k) := fun hr =>
          (SimpleGraph.edist_ne_top_iff_reachable.mpr hr) htop
        have hnot_K : ¬ (K k).Reachable (κ (u_e k)) (κ (v_e k)) := fun hr =>
          hnot_G ((heq_k (u_e k) (v_e k)).mpr hr)
        have hne_κ : κ (u_e k) ≠ κ (v_e k) := fun h =>
          hnot_K (h ▸ SimpleGraph.Reachable.refl _)
        have heq_succ : ∀ x y : V, (G (k + 1)).Reachable x y ↔ (K (k + 1)).Reachable (κ x) (κ y) := by
          intro x y
          rw [hstep k hk_lt, hK_succ, reachable_addEdge_iff, reachable_addEdge_iff,
            heq_k x y, heq_k x (u_e k), heq_k (v_e k) y, heq_k x (v_e k), heq_k (u_e k) y]
        have hacyc_succ : (K (k + 1)).IsAcyclic := by
          rw [hK_succ]; exact isAcyclic_addEdge_of_not_reachable (K k) hacyc_k hnot_K
        have hR_succ : R (k + 1) = insert k (R k) := by
          simp [R, Finset.range_add_one, Finset.filter_insert, htop]
        have hadj_succ : ∀ ℓ ∈ R (k + 1), κ (u_e ℓ) ≠ κ (v_e ℓ) ∧ (K (k + 1)).Adj (κ (u_e ℓ)) (κ (v_e ℓ)) := by
          intro ℓ hℓ
          rw [hR_succ, Finset.mem_insert] at hℓ
          rw [hK_succ]
          rcases hℓ with rfl | hℓk
          · exact ⟨hne_κ, Or.inr ⟨Set.mem_singleton _, hne_κ⟩⟩
          · exact ⟨(hadj_k ℓ hℓk).1, le_addEdge _ _ _ (hadj_k ℓ hℓk).2⟩
        have hinj_succ : ∀ ℓ₁ ∈ R (k + 1), ∀ ℓ₂ ∈ R (k + 1),
            s(κ (u_e ℓ₁), κ (v_e ℓ₁)) = s(κ (u_e ℓ₂), κ (v_e ℓ₂)) → ℓ₁ = ℓ₂ := by
          intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hpair
          rw [hR_succ, Finset.mem_insert] at hℓ₁ hℓ₂
          rcases hℓ₁ with rfl | h1 <;> rcases hℓ₂ with rfl | h2
          · rfl
          · exfalso
            have hadj2 := (hadj_k ℓ₂ h2).2
            rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rw [← ha, ← hb] at hadj2; exact hnot_K hadj2.reachable
            · rw [← ha, ← hb] at hadj2; exact hnot_K hadj2.symm.reachable
          · exfalso
            have hadj1 := (hadj_k ℓ₁ h1).2
            rcases Sym2.eq_iff.mp hpair.symm with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rw [← ha, ← hb] at hadj1; exact hnot_K hadj1.reachable
            · rw [← ha, ← hb] at hadj1; exact hnot_K hadj1.symm.reachable
          · exact hinj_k ℓ₁ h1 ℓ₂ h2 hpair
        exact ⟨heq_succ, hacyc_succ, hadj_succ, hinj_succ⟩
      · have hK_succ : K (k + 1) = K k := by dsimp only [K, contractedGraph]; rw [if_neg htop]
        have hR_succ : R (k + 1) = R k := by
          simp [R, Finset.range_add_one, Finset.filter_insert, htop]
        have hr_G : (G k).Reachable (u_e k) (v_e k) :=
          SimpleGraph.edist_ne_top_iff_reachable.mp htop
        have heq_succ : ∀ x y : V, (G (k + 1)).Reachable x y ↔ (K (k + 1)).Reachable (κ x) (κ y) := by
          intro x y
          rw [hstep k hk_lt, hK_succ, reachable_addEdge_iff, ← heq_k x y]
          constructor
          · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact h
            · exact h1.trans (hr_G.trans h2)
            · exact h1.trans (hr_G.symm.trans h2)
          · exact Or.inl
        rw [hK_succ] at heq_succ
        rw [hK_succ, hR_succ]
        exact ⟨heq_succ, hacyc_k, hadj_k, hinj_k⟩
  obtain ⟨h1, h2, h3, h4⟩ := hmain m hm
  refine ⟨h1, h2, h3, h4, fun a b => ?_⟩
  refine Finset.card_le_one.mpr fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ => ?_
  have e1 := (Finset.mem_filter.mp hℓ₁).2
  have e2 := (Finset.mem_filter.mp hℓ₂).2
  exact h4 ℓ₁ (Finset.mem_filter.mp hℓ₁).1 ℓ₂ (Finset.mem_filter.mp hℓ₂).1 (e1.trans e2.symm)

/-- Contracted multigraph `M_0 - e` (deleting the single edge `e` from `GH`, then contracting `G_0`
components into simple adjacency). -/
def M0MinusEdge (GH G0 : SimpleGraph V) (e : Sym2 V) : SimpleGraph G0.ConnectedComponent where
  Adj a b := a ≠ b ∧ ∃ x y : V,
    G0.connectedComponentMk x = a ∧ G0.connectedComponentMk y = b ∧ GH.Adj x y ∧ s(x, y) ≠ e
  symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, hadj, hne_e⟩ =>
    ⟨hne.symm, y, x, hy, hx, hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Theorem 3b (Reconnection-Gated Shortcut Theorem)**:
If edge `e_ℓ = {u_ℓ, v_ℓ}` acts as a shortcut at step `ℓ < q` of a distinct-edge schedule
(`(G ℓ).edist (u_ℓ) (v_ℓ) < ⊤`) and `κ(u_ℓ) ≠ κ(v_ℓ)`, then
`dist_{M_0 - e_ℓ}(κ(u_ℓ), κ(v_ℓ)) ≤ |R_ℓ| ≤ |R_q|`. -/
theorem reconnection_gated_shortcut
    {GH : SimpleGraph V} {q : ℕ} (G : ℕ → SimpleGraph V) (u_e v_e : ℕ → V)
    (hstep : ∀ j < q, G (j + 1) = addEdge (G j) (u_e j) (v_e j))
    (hsub_H : ∀ j < q, GH.Adj (u_e j) (v_e j))
    (hinj : Set.InjOn (fun j => s(u_e j, v_e j)) (Finset.range q : Set ℕ))
    {ℓ : ℕ} (hℓ : ℓ < q)
    (hsh : (G ℓ).edist (u_e ℓ) (v_e ℓ) < ⊤) :
    let κ : V → (G 0).ConnectedComponent := (G 0).connectedComponentMk
    let R : ℕ → Finset ℕ := fun m => (Finset.range m).filter fun j => (G j).edist (u_e j) (v_e j) = ⊤
    (M0MinusEdge GH (G 0) s(u_e ℓ, v_e ℓ)).edist (κ (u_e ℓ)) (κ (v_e ℓ)) ≤ ((R q).card : ℕ∞) := by
  classical
  intro κ R
  have hinv := contraction_forest_invariant G u_e v_e hstep ℓ (le_of_lt hℓ)
  set K := contractedGraph G u_e v_e
  have hreach_G : (G ℓ).Reachable (u_e ℓ) (v_e ℓ) :=
    SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt hsh)
  have hreach_K : (K ℓ).Reachable (κ (u_e ℓ)) (κ (v_e ℓ)) := (hinv.1 (u_e ℓ) (v_e ℓ)).mp hreach_G
  -- Every edge of `K m` comes from some `j ∈ R m`.
  have hK_edges : ∀ m ≤ q, ∀ a b : (G 0).ConnectedComponent,
      (K m).Adj a b → ∃ j ∈ R m, s(a, b) = s(κ (u_e j), κ (v_e j)) ∧ a ≠ b := by
    intro m hm
    induction m with
    | zero => intro a b hab; exact False.elim hab
    | succ k ih =>
      intro a b hab
      by_cases htop : (G k).edist (u_e k) (v_e k) = ⊤
      · have hK_s : K (k + 1) = addEdge (K k) (κ (u_e k)) (κ (v_e k)) := by
          dsimp only [K, contractedGraph]; rw [if_pos htop]
        rw [hK_s] at hab
        have hR_s : R (k + 1) = insert k (R k) := by
          simp [R, Finset.range_add_one, Finset.filter_insert, htop]
        rcases hab with hprev | ⟨heq, hne⟩
        · obtain ⟨j, hj, hp, hne'⟩ := ih (Nat.le_of_lt (Nat.lt_of_succ_le hm)) a b hprev
          exact ⟨j, by rw [hR_s]; exact Finset.mem_insert_of_mem hj, hp, hne'⟩
        · exact ⟨k, by rw [hR_s]; exact Finset.mem_insert_self k _, heq, hne⟩
      · have hK_s : K (k + 1) = K k := by dsimp only [K, contractedGraph]; rw [if_neg htop]
        have hR_s : R (k + 1) = R k := by
          simp [R, Finset.range_add_one, Finset.filter_insert, htop]
        rw [hK_s] at hab
        rw [hR_s]
        exact ih (Nat.le_of_lt (Nat.lt_of_succ_le hm)) a b hab
  have hK_le_M0 : K ℓ ≤ M0MinusEdge GH (G 0) s(u_e ℓ, v_e ℓ) := by
    intro a b hab
    obtain ⟨j, hj, hpair, hne⟩ := hK_edges ℓ (le_of_lt hℓ) a b hab
    have hj_lt : j < ℓ := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj_ne_ℓ : j ≠ ℓ := ne_of_lt hj_lt
    have he_ne : s(u_e j, v_e j) ≠ s(u_e ℓ, v_e ℓ) := fun heq =>
      hj_ne_ℓ (hinj (Finset.mem_range.mpr (lt_trans hj_lt hℓ)) (Finset.mem_range.mpr hℓ) heq)
    rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨hne, u_e j, v_e j, ha.symm, hb.symm, hsub_H j (lt_trans hj_lt hℓ), he_ne⟩
    · exact ⟨hne, v_e j, u_e j, ha.symm, hb.symm, (hsub_H j (lt_trans hj_lt hℓ)).symm,
        by rwa [Sym2.eq_swap]⟩
  obtain ⟨p0⟩ := hreach_K
  let p := p0.bypass
  have hp_nodup : p.edges.Nodup := (SimpleGraph.Walk.bypass_isPath p0).isTrail.edges_nodup
  have hp_sub : p.edges.toFinset ⊆ (R ℓ).image (fun j => s(κ (u_e j), κ (v_e j))) := by
    intro e he
    have he_list : e ∈ p.edges := List.mem_toFinset.mp he
    have hadj : e ∈ (K ℓ).edgeSet := p.edges_subset_edgeSet he_list
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨j, hj, hpair, _⟩ := hK_edges ℓ (le_of_lt hℓ) a b hadj
      exact Finset.mem_image.mpr ⟨j, hj, hpair.symm⟩
  have hlen_le : p.length ≤ (R q).card := by
    have h1 : p.length = p.edges.toFinset.card := by
      rw [List.toFinset_card_of_nodup hp_nodup, SimpleGraph.Walk.length_edges]
    have h2 : p.edges.toFinset.card ≤ (R ℓ).card :=
      le_trans (Finset.card_le_card hp_sub) Finset.card_image_le
    have h3 : R ℓ ⊆ R q := Finset.filter_subset_filter _ (Finset.range_mono (le_of_lt hℓ))
    exact le_trans (by omega) (Finset.card_le_card h3)
  calc (M0MinusEdge GH (G 0) s(u_e ℓ, v_e ℓ)).edist (κ (u_e ℓ)) (κ (v_e ℓ))
      ≤ (K ℓ).edist (κ (u_e ℓ)) (κ (v_e ℓ)) := edist_anti_graph hK_le_M0 _ _
    _ ≤ (p.length : ℕ∞) := SimpleGraph.edist_le p
    _ ≤ ((R q).card : ℕ∞) := ENat.natCast_le_natCast.mpr hlen_le

end Block5_ContractionForest

/-! ============================================================================
    BLOCK 6: Combinatorial Direction D — Component-Diameter Shortest-Path Cap,
             Sharp Local-Interval Shortcut Ceiling, Parallel-Deleted Bipartite
             Reconnection Ceiling, & Fixed-Radius Step-Profile Universal Bound
    ============================================================================ -/

section Block6_SharpSandwichAndUniv

/-- Initial-component eccentricity `ecc_{G_0}(x) = max_{z ∈ V_{κ(x)}} h_{G_0}(x, z)`. -/
noncomputable def compEcc [Fintype V] (G0 : SimpleGraph V) (x : V) : ℕ :=
  letI := Classical.decRel G0.Reachable
  (Finset.univ.filter (fun z => G0.Reachable x z)).sup (fun z => (G0.edist x z).toNat)

/-- Initial-component diameter `diam(V_c) = max_{x, y ∈ V_c} h_{G_0}(x, y)`. -/
noncomputable def compDiam [Fintype V] (G0 : SimpleGraph V) (c : G0.ConnectedComponent) : ℕ :=
  letI := Classical.decEq G0.ConnectedComponent
  let Vc := Finset.univ.filter (fun x => G0.connectedComponentMk x = c)
  (Vc ×ˢ Vc).sup (fun p => (G0.edist p.1 p.2).toNat)

lemma edist_toNat_le_compEcc [Fintype V] (G0 : SimpleGraph V) {x z : V} (hr : G0.Reachable x z) :
    (G0.edist x z).toNat ≤ compEcc G0 x := by
  classical
  unfold compEcc
  exact Finset.le_sup (f := fun w => (G0.edist x w).toNat)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hr⟩)

lemma compEcc_le_compDiam [Fintype V] (G0 : SimpleGraph V) (x : V) :
    compEcc G0 x ≤ compDiam G0 (G0.connectedComponentMk x) := by
  classical
  unfold compEcc compDiam
  refine Finset.sup_le fun z hz => ?_
  have hr : G0.Reachable x z := (Finset.mem_filter.mp hz).2
  have hcz : G0.connectedComponentMk z = G0.connectedComponentMk x :=
    (SimpleGraph.ConnectedComponent.eq.mpr hr).symm
  have hmem : (x, z) ∈ (Finset.univ.filter (fun u => G0.connectedComponentMk u = G0.connectedComponentMk x)) ×ˢ
      (Finset.univ.filter (fun u => G0.connectedComponentMk u = G0.connectedComponentMk x)) :=
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hcz⟩⟩
  exact Finset.le_sup (f := fun p : V × V => (G0.edist p.1 p.2).toNat) (by convert hmem)

/-- Every component's diameter is at most `|V_c| - 1`. -/
lemma compDiam_le_card_sub_one [Fintype V] (G0 : SimpleGraph V) (c : G0.ConnectedComponent) :
    letI := Classical.decEq G0.ConnectedComponent
    compDiam G0 c ≤ (Finset.univ.filter (fun x => G0.connectedComponentMk x = c)).card - 1 := by
  classical
  unfold compDiam
  refine Finset.sup_le fun p hp => ?_
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  have hc1 : G0.connectedComponentMk p.1 = c := (Finset.mem_filter.mp hp1).2
  have hc2 : G0.connectedComponentMk p.2 = c := (Finset.mem_filter.mp hp2).2
  have hr : G0.Reachable p.1 p.2 := SimpleGraph.ConnectedComponent.exact (hc1.trans hc2.symm)
  obtain ⟨w0, hw0⟩ := hr.exists_walk_length_eq_edist
  let w := w0.bypass
  have hw_path : w.IsPath := SimpleGraph.Walk.bypass_isPath w0
  have hw_sub : w.support.toFinset ⊆ Finset.univ.filter (fun x => G0.connectedComponentMk x = c) := by
    intro u hu
    have hu_mem : u ∈ w.support := List.mem_toFinset.mp hu
    have hru : G0.Reachable p.1 u := ⟨w.takeUntil u hu_mem⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u,
      (SimpleGraph.ConnectedComponent.eq.mpr hru).symm.trans hc1⟩
  have hcard_le : w.length + 1 ≤ (Finset.univ.filter (fun x => G0.connectedComponentMk x = c)).card := by
    rw [← SimpleGraph.Walk.length_support w, ← List.toFinset_card_of_nodup hw_path.support_nodup]
    exact Finset.card_le_card hw_sub
  have hed_le : (G0.edist p.1 p.2).toNat ≤ w.length := by
    have h1 : G0.edist p.1 p.2 ≤ (w.length : ℕ∞) := SimpleGraph.edist_le w
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (SimpleGraph.edist_ne_top_iff_reachable.mpr hr)
    rw [← hd] at h1 ⊢
    simpa [ENat.toNat_coe] using ENat.natCast_le_natCast.mp h1
  omega

/-- Component-diameter shortest-path cap `h̄_{G_0}^{comp}(x, y)` (Theorem 4b). -/
noncomputable def compDistCap [Fintype V] (G0 : SimpleGraph V) (x y : V) : ℕ :=
  letI := Classical.decRel G0.Reachable
  letI := Classical.decEq G0.ConnectedComponent
  letI := Fintype.ofFinite G0.ConnectedComponent
  if G0.Reachable x y then (G0.edist x y).toNat
  else compEcc G0 x + compEcc G0 y +
    (∑ c ∈ (Finset.univ.erase (G0.connectedComponentMk x)).erase (G0.connectedComponentMk y),
      compDiam G0 c) + (Fintype.card G0.ConnectedComponent - 1)

lemma compDistCap_comm [Fintype V] (G0 : SimpleGraph V) (x y : V) :
    compDistCap G0 x y = compDistCap G0 y x := by
  classical
  unfold compDistCap
  by_cases hr : G0.Reachable x y
  · rw [if_pos hr, if_pos hr.symm, SimpleGraph.edist_comm]
  · have hr' : ¬ G0.Reachable y x := fun h => hr h.symm
    rw [if_neg hr, if_neg hr', Finset.erase_right_comm]
    omega

/-- Pair-level component-diameter shortest-path cap `h̄_{G_0}^{comp}(k)`. -/
noncomputable def compDistCapPair [Fintype V] (G0 : SimpleGraph V) (k : Sym2 V) : ℕ :=
  Sym2.lift ⟨compDistCap G0, compDistCap_comm G0⟩ k

@[simp] lemma compDistCapPair_mk [Fintype V] (G0 : SimpleGraph V) (x y : V) :
    compDistCapPair G0 s(x, y) = compDistCap G0 x y := rfl

/-- Component-diameter detour cap `s̄^{comp}(e) = h̄_{G_0}^{comp}(u, v) - 1`. -/
noncomputable def compDetourCap [Fintype V] (G0 : SimpleGraph V) (u v : V) : ℕ :=
  compDistCap G0 u v - 1

/-- Helper: greedy last-visit split of any walk starting in `P` and ending outside `P`. -/
lemma walk_split_last_pred {G : SimpleGraph V} (P : V → Prop) [DecidablePred P] :
    ∀ (L : ℕ) {x y : V} (p : G.Walk x y), p.length ≤ L → P x → ¬ P y →
      ∃ (z w : V) (p₁ : G.Walk x z) (hadj : G.Adj z w) (p₃ : G.Walk w y),
        p.length = p₁.length + 1 + p₃.length ∧ P z ∧
        (∀ u ∈ p₃.support, ¬ P u) ∧ (∀ u ∈ p₃.support, u ∈ p.support) := by
  intro L
  induction L with
  | zero =>
    intro x y p hlen hx hny
    cases p with
    | nil => exact False.elim (hny hx)
    | cons _ _ => simp at hlen
  | succ L ih =>
    intro x y p hlen hx hny
    cases p with
    | nil => exact False.elim (hny hx)
    | @cons _ v _ hadj q =>
      simp only [SimpleGraph.Walk.length_cons] at hlen
      by_cases hq : ∃ u ∈ q.support, P u
      · obtain ⟨u, hu_mem, huP⟩ := hq
        let qa := q.takeUntil u hu_mem
        let qb := q.dropUntil u hu_mem
        have hspec_eq : qa.append qb = q := SimpleGraph.Walk.take_spec q hu_mem
        have hlen_split : q.length = qa.length + qb.length := by
          have := congrArg SimpleGraph.Walk.length hspec_eq
          rw [SimpleGraph.Walk.length_append] at this
          exact this.symm
        obtain ⟨z, w, p₁', hadj', p₃, hlen', hzP, hnoP, hsub'⟩ :=
          ih qb (by omega) huP hny
        refine ⟨z, w, (SimpleGraph.Walk.cons hadj qa).append p₁', hadj', p₃, ?_, hzP, hnoP, ?_⟩
        · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]; omega
        · intro t ht
          have ht_qb : t ∈ qb.support := hsub' t ht
          have ht_q : t ∈ q.support := by
            rw [← hspec_eq, SimpleGraph.Walk.support_append]
            cases hqb : qb with
            | nil =>
              rw [hqb, SimpleGraph.Walk.support_nil, List.mem_singleton] at ht_qb
              subst ht_qb
              exact List.mem_append_left _ qa.end_mem_support
            | cons _ _ =>
              rw [hqb, SimpleGraph.Walk.support_cons, List.mem_cons] at ht_qb
              rcases ht_qb with rfl | htail
              · exact List.mem_append_left _ qa.end_mem_support
              · exact List.mem_append_right _ (by simpa [SimpleGraph.Walk.support_cons] using htail)
          exact List.mem_cons_of_mem x ht_q
      · push Not at hq
        exact ⟨x, v, .nil, hadj, q, by simp; omega, hx, hq,
          fun t ht => List.mem_cons_of_mem x ht⟩

/-- **Theorem 4b(1) (Universal Component-Diameter Shortest-Path Cap)**:
For EVERY graph `G ≥ G_0` and every `G`-reachable pair `(x, y)`:
`h_G(x, y) ≤ h̄_{G_0}^{comp}(x, y) ≤ h̄_{G_0}(x, y) = min(h_{G_0}(x, y), n - 1)`. -/
theorem component_diameter_dist_cap
    [Fintype V] {G0 G : SimpleGraph V} (hG0G : G0 ≤ G) {x y : V} (hreach : G.Reachable x y) :
    G.edist x y ≤ (compDistCap G0 x y : ℕ∞) ∧
    compDistCap G0 x y ≤ polyDistCap G0 s(x, y) := by
  classical
  letI := Fintype.ofFinite G0.ConnectedComponent
  set κ := G0.connectedComponentMk
  -- Part 1: `G.edist x y ≤ compDistCap G0 x y`
  have h1 : G.edist x y ≤ (compDistCap G0 x y : ℕ∞) := by
    by_cases hr0 : G0.Reachable x y
    · simp only [compDistCap, hr0, ↓reduceIte]
      have hfin0 : G0.edist x y < ⊤ := lt_top_iff_ne_top.mpr (SimpleGraph.edist_ne_top_iff_reachable.mpr hr0)
      obtain ⟨d0, hd0⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin0)
      have hanti := edist_anti_graph hG0G x y
      rw [← hd0] at hanti ⊢
      simpa using hanti
    · -- Core greedy last-visit induction on the set `S` of available components!
      have hind : ∀ (m : ℕ) (S : Finset G0.ConnectedComponent) (a b : V) (p : G.Walk a b),
          S.card ≤ m →
          (p.length : ℕ∞) = G.edist a b →
          κ a ≠ κ b →
          (∀ u ∈ p.support, κ u ∈ S) →
          p.length ≤ compEcc G0 a + compEcc G0 b +
            (∑ c ∈ (S.erase (κ a)).erase (κ b), compDiam G0 c) + (S.card - 1) := by
        intro m
        induction m with
        | zero =>
          intro S a b p hSm _ hne hsupp
          have haS : κ a ∈ S := hsupp a (SimpleGraph.Walk.start_mem_support p)
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨κ a, haS⟩
          omega
        | succ m ih =>
          intro S a b p hSm hshort hne hsupp
          have haS : κ a ∈ S := hsupp a (SimpleGraph.Walk.start_mem_support p)
          have hbS : κ b ∈ S := hsupp b (SimpleGraph.Walk.end_mem_support p)
          obtain ⟨z, w, p₁, hadj, p₃, hlen_eq, hzκ, hno_a, hsub_p⟩ :=
            walk_split_last_pred (fun u => κ u = κ a) p.length p le_rfl rfl (Ne.symm hne)
          -- `p₁` and `p₃` are shortest walks in `G`!
          have hp1_le : p₁.length ≤ compEcc G0 a := by
            have hle_G : (p₁.length : ℕ∞) ≤ G.edist a z := by
              by_contra hgt; push Not at hgt
              have hfin_az : G.edist a z < ⊤ := lt_of_lt_of_le hgt (le_of_lt (ENat.natCast_lt_top _))
              obtain ⟨q1, hq1⟩ := (SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt hfin_az)).exists_walk_length_eq_edist
              have hq1_lt : q1.length < p₁.length := ENat.natCast_lt_natCast.mp (by rw [hq1]; exact hgt)
              let palt := q1.append (.cons hadj p₃)
              have hle_ed : G.edist a b ≤ (palt.length : ℕ∞) := SimpleGraph.edist_le palt
              rw [← hshort] at hle_ed
              have hnat : p.length ≤ palt.length := ENat.natCast_le_natCast.mp hle_ed
              simp only [palt, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at hnat
              omega
            have hrz : G0.Reachable a z := SimpleGraph.ConnectedComponent.exact hzκ.symm
            have hle_G0 : (p₁.length : ℕ∞) ≤ G0.edist a z := le_trans hle_G (edist_anti_graph hG0G a z)
            obtain ⟨d0, hd0⟩ := ENat.ne_top_iff_exists.mp (SimpleGraph.edist_ne_top_iff_reachable.mpr hrz)
            have hnat : p₁.length ≤ (G0.edist a z).toNat := by
              rw [← hd0] at hle_G0 ⊢
              simpa using ENat.natCast_le_natCast.mp hle_G0
            exact le_trans hnat (edist_toNat_le_compEcc G0 hrz)
          have hp3_short : (p₃.length : ℕ∞) = G.edist w b := by
            apply le_antisymm _ (SimpleGraph.edist_le p₃)
            by_contra hgt; push Not at hgt
            have hfin_wb : G.edist w b < ⊤ := lt_of_lt_of_le hgt (le_of_lt (ENat.natCast_lt_top _))
            obtain ⟨q3, hq3⟩ := (SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt hfin_wb)).exists_walk_length_eq_edist
            have hq3_lt : q3.length < p₃.length := ENat.natCast_lt_natCast.mp (by rw [hq3]; exact hgt)
            let palt := p₁.append (.cons hadj q3)
            have hle_ed : G.edist a b ≤ (palt.length : ℕ∞) := SimpleGraph.edist_le palt
            rw [← hshort] at hle_ed
            have hnat : p.length ≤ palt.length := ENat.natCast_le_natCast.mp hle_ed
            simp only [palt, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at hnat
            omega
          by_cases hwb : κ w = κ b
          · -- Direct hop into target component `κ b`!
            have hp3_le : p₃.length ≤ compEcc G0 b := by
              have hrbw : G0.Reachable b w := SimpleGraph.ConnectedComponent.exact hwb.symm
              have hle_G0 : (p₃.length : ℕ∞) ≤ G0.edist b w := by
                rw [hp3_short, SimpleGraph.edist_comm]; exact edist_anti_graph hG0G b w
              obtain ⟨d0, hd0⟩ := ENat.ne_top_iff_exists.mp (SimpleGraph.edist_ne_top_iff_reachable.mpr hrbw)
              have hnat : p₃.length ≤ (G0.edist b w).toNat := by
                rw [← hd0] at hle_G0 ⊢
                simpa using ENat.natCast_le_natCast.mp hle_G0
              exact le_trans hnat (edist_toNat_le_compEcc G0 hrbw)
            have hScard2 : 2 ≤ S.card := by
              have hsub : ({κ a, κ b} : Finset G0.ConnectedComponent) ⊆ S := by
                intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc with rfl | rfl <;> assumption
              calc 2 = ({κ a, κ b} : Finset G0.ConnectedComponent).card := (Finset.card_pair hne).symm
                _ ≤ S.card := Finset.card_le_card hsub
            omega
          · -- Recurse on `S' = S.erase (κ a)`!
            let S' := S.erase (κ a)
            have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem haS
            have hS'_le_m : S'.card ≤ m := by omega
            have hsupp3 : ∀ u ∈ p₃.support, κ u ∈ S' := fun u hu =>
              Finset.mem_erase.mpr ⟨hno_a u hu, hsupp u (hsub_p u hu)⟩
            have hih := ih S' w b p₃ hS'_le_m hp3_short hwb hsupp3
            have hw_mem : κ w ∈ (S.erase (κ a)).erase (κ b) :=
              Finset.mem_erase.mpr ⟨hwb, hsupp3 w (SimpleGraph.Walk.start_mem_support p₃)⟩
            have hsum_split : ∑ c ∈ (S.erase (κ a)).erase (κ b), compDiam G0 c
                = compDiam G0 (κ w) + ∑ c ∈ ((S.erase (κ a)).erase (κ b)).erase (κ w), compDiam G0 c :=
              (Finset.add_sum_erase _ _ hw_mem).symm
            have hcomm : ((S.erase (κ a)).erase (κ b)).erase (κ w) = (S'.erase (κ w)).erase (κ b) := by
              simp only [S', Finset.erase_right_comm]
            have hwecc : compEcc G0 w ≤ compDiam G0 (κ w) := compEcc_le_compDiam G0 w
            have hScard2 : 2 ≤ S.card := by
              have hsub : ({κ a, κ b} : Finset G0.ConnectedComponent) ⊆ S := by
                intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc with rfl | rfl <;> assumption
              calc 2 = ({κ a, κ b} : Finset G0.ConnectedComponent).card := (Finset.card_pair hne).symm
                _ ≤ S.card := Finset.card_le_card hsub
            rw [hsum_split, hcomm]
            omega
      obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
      have hne_κ : κ x ≠ κ y := fun h => hr0 (SimpleGraph.ConnectedComponent.exact h)
      have hbound := hind (Fintype.card G0.ConnectedComponent) Finset.univ x y p
        (by rw [Finset.card_univ]) hp hne_κ (fun _ _ => Finset.mem_univ _)
      simp only [compDistCap, hr0, ↓reduceIte]
      rw [← hp]
      exact ENat.natCast_le_natCast.mpr (by simpa [Finset.card_univ] using hbound)
  -- Part 2: `compDistCap G0 x y ≤ polyDistCap G0 s(x, y)`
  have h2 : compDistCap G0 x y ≤ polyDistCap G0 s(x, y) := by
    unfold polyDistCap
    simp only [pairDist_mk]
    by_cases hr0 : G0.Reachable x y
    · simp only [compDistCap, hr0, ↓reduceIte]
      have hle_n1 := edist_le_card_sub_one G0 hr0
      rw [min_eq_left hle_n1]
    · simp only [compDistCap, hr0, ↓reduceIte]
      have htop : G0.edist x y = ⊤ := SimpleGraph.edist_eq_top_of_not_reachable hr0
      rw [htop, min_eq_right le_top, ENat.toNat_coe]
      -- Sum `|V_c| - 1` over all components `c` equals `n - c0`!
      have hne_κ : κ x ≠ κ y := fun h => hr0 (SimpleGraph.ConnectedComponent.exact h)
      have hx_le : compEcc G0 x ≤ compDiam G0 (κ x) := compEcc_le_compDiam G0 x
      have hy_le : compEcc G0 y ≤ compDiam G0 (κ y) := compEcc_le_compDiam G0 y
      have hsum_all : compDiam G0 (κ x) + compDiam G0 (κ y) +
            ∑ c ∈ (Finset.univ.erase (κ x)).erase (κ y), compDiam G0 c
          = ∑ c : G0.ConnectedComponent, compDiam G0 c := by
        rw [← Finset.add_sum_erase Finset.univ (compDiam G0) (Finset.mem_univ (κ x))]
        have hy_mem : κ y ∈ Finset.univ.erase (κ x) :=
          Finset.mem_erase.mpr ⟨hne_κ.symm, Finset.mem_univ (κ y)⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase (κ x)) (compDiam G0) hy_mem]; omega
      have hdiam_sum : ∑ c : G0.ConnectedComponent, compDiam G0 c + Fintype.card G0.ConnectedComponent
          ≤ Fintype.card V := by
        have hstep : ∀ c : G0.ConnectedComponent,
            compDiam G0 c + 1 ≤ (Finset.univ.filter (fun v : V => κ v = c)).card := by
          intro c
          obtain ⟨v0, hv0⟩ := Quot.exists_rep c
          have hpos : 1 ≤ (Finset.univ.filter (fun v : V => κ v = c)).card :=
            Finset.card_pos.mpr ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hv0⟩⟩
          have hd : compDiam G0 c ≤ (Finset.univ.filter (fun v : V => κ v = c)).card - 1 := by
            convert compDiam_le_card_sub_one G0 c
          omega
        have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset G0.ConnectedComponent))
          (fun c _ => hstep c)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum_le
        have hpart : ∑ c : G0.ConnectedComponent, (Finset.univ.filter (fun v : V => κ v = c)).card
            = Fintype.card V := by
          have hpd : Set.PairwiseDisjoint
              ((Finset.univ : Finset G0.ConnectedComponent) : Set G0.ConnectedComponent)
              (fun c => Finset.univ.filter (fun v : V => κ v = c)) := by
            intro c₁ _ c₂ _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hcov : Finset.univ.biUnion (fun c : G0.ConnectedComponent =>
              Finset.univ.filter (fun v : V => κ v = c)) = Finset.univ := by
            ext v; simp
          have hbi := Finset.card_biUnion hpd
          rw [hcov, Finset.card_univ] at hbi
          exact hbi.symm
        omega
      have hc0_pos : 1 ≤ Fintype.card G0.ConnectedComponent :=
        Fintype.card_pos_iff.mpr ⟨κ x⟩
      have hfinal : compEcc G0 x + compEcc G0 y +
          ∑ c ∈ (Finset.univ.erase (κ x)).erase (κ y), compDiam G0 c +
          (Fintype.card G0.ConnectedComponent - 1) ≤ Fintype.card V - 1 := by omega
      convert hfinal using 2
  exact ⟨h1, h2⟩

/-- Exact local-interval response increment `ψ_w(a, b, s) = max_{a ≤ d < b} [w(d) - w(min(b, d+s))]`
(primary definition valid for all `s ≥ 0`; equals `0` when `s = 0` or `b ≤ a`). -/
noncomputable def psiLocal (w : ℝ → ℝ) (a b s : ℕ) : ℝ :=
  if h : a < b then
    (Finset.Ico a b).sup' (Finset.nonempty_Ico.mpr h) fun d =>
      w (d : ℝ) - w ((min b (d + s) : ℕ) : ℝ)
  else 0

/-- Sharper polynomial-time shortcut ceiling `Γ̂_{sharp}^{sh}(e)` (Theorem 4b). -/
noncomputable def sharpShCeiling [Fintype V] (P : DemandPrior V)
    (GH G0 : SimpleGraph V) (u v : V) (w : ℝ → ℝ) : ℝ :=
  if (GH.deleteEdges {s(u, v)}).edist u v = ⊤ then 0
  else
    ∑ k ∈ P.Ω.filter (fun k => polyThroughMin GH u v k < (compDistCapPair G0 k : ℕ∞)),
      P.π k * psiLocal w (polyThroughMin GH u v k).toNat (compDistCapPair G0 k) (compDetourCap G0 u v)

/-- **Theorem 4b(2) (Soundness & Universal Domination of `sharpShCeiling` over `polyShCeiling`)**:
For every shortcut state `G_0 ≤ G ≤ GH - e` (`G.edist u v < ⊤`):
`Γ_w(G, G + e) ≤ sharpShCeiling GH G0 u v w ≤ polyShCeiling GH G0 u v w`! -/
theorem sharp_sh_ceiling_sound_and_dom
    [Fintype V] (P : DemandPrior V) {GH G0 G : SimpleGraph V} {u v : V}
    (hGH_adj : GH.Adj u v) (hG0G : G0 ≤ G) (hGGHe : G ≤ GH.deleteEdges {s(u, v)})
    (hfin_uv : G.edist u v < ⊤)
    {w : ℝ → ℝ} (hw_anti : Antitone (fun m : ℕ => w (m : ℝ)))
    (hw_nn : ∀ m : ℕ, 0 ≤ w (m : ℝ)) (hw_le1 : ∀ m : ℕ, w (m : ℝ) ≤ 1) :
    P.repairGain G (addEdge G u v) w ≤ P.sharpShCeiling GH G0 u v w ∧
    P.sharpShCeiling GH G0 u v w ≤ P.polyShCeiling GH G0 u v w := by
  have huv : u ≠ v := hGH_adj.ne
  set Ge := addEdge G u v
  set GHe := GH.deleteEdges {s(u, v)}
  have hGHe_fin : GHe.edist u v < ⊤ := lt_of_le_of_lt (edist_anti_graph hGGHe u v) hfin_uv
  have hsh_eq : P.repairGain G Ge w = P.shGain G Ge w :=
    (P.single_edge_gain_dichotomy G huv w).2 hfin_uv |>.2
  set Lw := discreteLip (fun m : ℕ => w (m : ℝ))
  have hLw_nn : 0 ≤ Lw := discreteLip_nonneg hw_anti hw_nn hw_le1
  have huv_r : G.Reachable u v := SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt hfin_uv)
  have hcomp_uv := component_diameter_dist_cap hG0G huv_r
  have hs_le_comp : (G.edist u v).toNat - 1 ≤ compDetourCap G0 u v := by
    obtain ⟨duv, hduv⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin_uv)
    have hduv_le : duv ≤ compDistCap G0 u v :=
      ENat.natCast_le_natCast.mp (by rw [hduv]; exact hcomp_uv.1)
    rw [← hduv, ENat.toNat_natCast]
    exact Nat.sub_le_sub_right hduv_le 1
  have hs_comp_le_poly : compDetourCap G0 u v ≤ polyDetourCap G0 u v := by
    unfold compDetourCap polyDetourCap
    have hle := hcomp_uv.2
    unfold polyDistCap at hle; simp only [pairDist_mk] at hle
    cases h0 : G0.edist u v with
    | top =>
      rw [h0, min_eq_right le_top, ENat.toNat_coe] at hle
      change compDistCap G0 u v - 1 ≤ Fintype.card V - 2
      omega
    | coe d0 =>
      rw [h0] at hle
      have hmin : (min (d0 : ℕ∞) ((Fintype.card V - 1 : ℕ) : ℕ∞)).toNat = min d0 (Fintype.card V - 1) := by
        rcases le_total d0 (Fintype.card V - 1) with h | h
        · rw [min_eq_left (ENat.natCast_le_natCast.mpr h), ENat.toNat_coe, min_eq_left h]
        · rw [min_eq_right (ENat.natCast_le_natCast.mpr h), ENat.toNat_coe, min_eq_right h]
      rw [hmin] at hle
      change compDistCap G0 u v - 1 ≤ min (d0 - 1) (Fintype.card V - 2)
      omega
  have hcap_le_poly : ∀ k : Sym2 V, compDistCapPair G0 k ≤ polyDistCap G0 k := by
    intro k
    induction k using Sym2.ind with
    | _ x y =>
      by_cases hr0 : G0.Reachable x y
      · exact (component_diameter_dist_cap (G := G0) le_rfl hr0).2
      · exact (component_diameter_dist_cap (G := ⊤) le_top
          (by by_cases hxy : x = y
              · exact hxy ▸ SimpleGraph.Reachable.refl _
              · exact SimpleGraph.Adj.reachable hxy)).2
  have hpsi_nn : ∀ a b s, 0 ≤ psiLocal w a b s := by
    intro a b s; unfold psiLocal; split_ifs with hab
    · refine le_trans ?_ (Finset.le_sup' (f := fun d : ℕ => w (d : ℝ) - w ((min b (d + s) : ℕ) : ℝ))
        (b := a) (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩))
      exact sub_nonneg.mpr (hw_anti (le_min (le_of_lt hab) (Nat.le_add_right a s)))
    · exact le_rfl
  constructor
  · -- (1) Soundness: `repairGain G Ge w ≤ sharpShCeiling GH G0 u v w`
    rw [hsh_eq]; unfold sharpShCeiling; rw [if_neg (ne_of_lt hGHe_fin)]
    have hpair_ineq : ∀ k ∈ P.finiteImproved G Ge,
        polyThroughMin GH u v k ≤ pairDist Ge k ∧
        pairDist G k ≤ (compDistCapPair G0 k : ℕ∞) := by
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨hlt, hfin⟩
      induction k using Sym2.ind with
      | _ x y =>
        simp only [pairDist_mk, compDistCapPair_mk] at hlt hfin ⊢
        constructor
        · have hupd := single_edge_edist_update G huv x y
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
        · exact (component_diameter_dist_cap hG0G
            (SimpleGraph.edist_ne_top_iff_reachable.mp (ne_of_lt hfin))).1
    have hsub : P.finiteImproved G Ge ⊆
        P.Ω.filter (fun k => polyThroughMin GH u v k < (compDistCapPair G0 k : ℕ∞)) := by
      intro k hk
      obtain ⟨h1, h2⟩ := hpair_ineq k hk
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
        lt_of_le_of_lt h1 (lt_of_lt_of_le (Finset.mem_filter.mp hk).2.1 h2)⟩
    have hdetour := (P.shortcut_detour_stretch_bounds G huv hfin_uv hw_anti hw_nn hw_le1 zero_lt_one).1
    unfold shGain
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ =>
        mul_nonneg (P.π_nonneg (Finset.mem_filter.mp hk).1) (hpsi_nn _ _ _))
    have hkΩ := (Finset.mem_filter.mp hk).1
    rcases (Finset.mem_filter.mp hk).2 with ⟨hlt, hfin⟩
    obtain ⟨h1, h2⟩ := hpair_ineq k hk
    have hfin' : pairDist Ge k < ⊤ := lt_trans hlt hfin
    have hfin_min : polyThroughMin GH u v k < ⊤ := lt_of_le_of_lt h1 hfin'
    obtain ⟨dG, hdG⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin)
    obtain ⟨dGe, hdGe⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin')
    obtain ⟨dMin, hdMin⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin_min)
    set dCap := compDistCapPair G0 k
    have hMin_le_Ge : dMin ≤ dGe := ENat.natCast_le_natCast.mp (by rw [hdMin, hdGe]; exact h1)
    have hGe_lt_G : dGe < dG := ENat.natCast_lt_natCast.mp (by rw [hdGe, hdG]; exact hlt)
    have hG_le_Cap : dG ≤ dCap := ENat.natCast_le_natCast.mp (by rw [hdG]; exact h2)
    have hdet_k := hdetour k hk
    rw [← hdG, ← hdGe, ENat.toNat_natCast, ENat.toNat_natCast] at hdet_k
    have hdet_nat : dG - dGe ≤ compDetourCap G0 u v := by
      obtain ⟨duv, hduv⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin_uv)
      have hduv_pos : 1 ≤ duv := by
        by_contra h0; push Not at h0
        have : duv = 0 := by omega
        rw [this, Nat.cast_zero] at hduv
        exact huv (SimpleGraph.edist_eq_zero_iff.mp hduv.symm)
      have hr : ((dG - dGe : ℕ) : ℝ) ≤ ((duv - 1 : ℕ) : ℝ) := by
        rw [← hduv, ENat.toNat_natCast] at hdet_k
        rw [Nat.cast_sub (le_of_lt hGe_lt_G), Nat.cast_sub hduv_pos, Nat.cast_one]
        exact hdet_k
      have hnat : dG - dGe ≤ duv - 1 := by exact_mod_cast hr
      exact le_trans hnat (by rwa [← hduv, ENat.toNat_natCast] at hs_le_comp)
    have hdG_le_min : dG ≤ min dCap (dGe + compDetourCap G0 u v) := le_min hG_le_Cap (by omega)
    rw [← hdG, ← hdGe, ← hdMin, evalExt_nat, evalExt_nat, ENat.toNat_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (P.π_nonneg hkΩ)
    unfold psiLocal
    rw [dif_pos (show dMin < dCap by omega)]
    have hle_w : w (dGe : ℝ) - w (dG : ℝ) ≤ w (dGe : ℝ) - w ((min dCap (dGe + compDetourCap G0 u v) : ℕ) : ℝ) := by
      linarith [hw_anti hdG_le_min]
    exact le_trans hle_w (Finset.le_sup'
      (f := fun d : ℕ => w (d : ℝ) - w ((min dCap (d + compDetourCap G0 u v) : ℕ) : ℝ))
      (b := dGe) (Finset.mem_Ico.mpr ⟨hMin_le_Ge, by omega⟩))
  · -- (2) Domination: `sharpShCeiling GH G0 u v w ≤ polyShCeiling GH G0 u v w`
    unfold sharpShCeiling polyShCeiling
    rw [if_neg (ne_of_lt hGHe_fin), if_neg (ne_of_lt hGHe_fin)]
    have hsub : P.Ω.filter (fun k => polyThroughMin GH u v k < (compDistCapPair G0 k : ℕ∞))
        ⊆ P.polyShortcutPairs GH G0 u v := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
        lt_of_lt_of_le (Finset.mem_filter.mp hk).2 (ENat.natCast_le_natCast.mpr (hcap_le_poly k))⟩
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_)
    · have hkΩ := (Finset.mem_filter.mp hk).1
      have hlt_comp := (Finset.mem_filter.mp hk).2
      have hfin_min : polyThroughMin GH u v k < ⊤ :=
        lt_of_lt_of_le hlt_comp (le_of_lt (ENat.natCast_lt_top _))
      obtain ⟨dMin, hdMin⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin_min)
      have hMin_lt : dMin < compDistCapPair G0 k :=
        ENat.natCast_lt_natCast.mp (by rw [hdMin]; exact hlt_comp)
      rw [← hdMin, evalExt_nat, ENat.toNat_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (P.π_nonneg hkΩ)
      unfold psiLocal; rw [dif_pos hMin_lt]
      refine Finset.sup'_le _ _ fun d hd => ?_
      rcases Finset.mem_Ico.mp hd with ⟨hd_ge, hd_lt⟩
      refine le_min ?_ ?_
      · have h1 : w (d : ℝ) ≤ w (dMin : ℝ) := hw_anti hd_ge
        have h2 : w (polyDistCap G0 k : ℝ) ≤ w ((min (compDistCapPair G0 k) (d + compDetourCap G0 u v) : ℕ) : ℝ) :=
          hw_anti (le_trans (min_le_left _ _) (hcap_le_poly k))
        linarith
      · have hle_d : d ≤ min (compDistCapPair G0 k) (d + compDetourCap G0 u v) :=
          le_min (le_of_lt hd_lt) (Nat.le_add_right d _)
        have hlip := sub_le_discreteLip_mul hw_nn hw_le1 hle_d
        have hdiff_le : min (compDistCapPair G0 k) (d + compDetourCap G0 u v) - d
            ≤ min (polyDetourCap G0 u v) (polyDistCap G0 k - dMin) := by
          have hcp := hcap_le_poly k
          exact le_min (le_trans (by omega) hs_comp_le_poly) (by omega)
        exact le_trans hlip (mul_le_mul_of_nonneg_left (by exact_mod_cast hdiff_le) hLw_nn)
    · have hkΩ := (Finset.mem_filter.mp hk).1
      have hlt_cap := (Finset.mem_filter.mp hk).2
      have hfin_min : polyThroughMin GH u v k < ⊤ :=
        lt_of_lt_of_le hlt_cap (le_of_lt (ENat.natCast_lt_top _))
      obtain ⟨dMin, hdMin⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfin_min)
      have hMin_le : dMin ≤ polyDistCap G0 k :=
        le_of_lt (ENat.natCast_lt_natCast.mp (by rw [hdMin]; exact hlt_cap))
      rw [← hdMin, evalExt_nat, ENat.toNat_natCast]
      exact mul_nonneg (P.π_nonneg hkΩ)
        (le_min (sub_nonneg.mpr (hw_anti hMin_le)) (mul_nonneg hLw_nn (Nat.cast_nonneg _)))

/-- Parallel edge class `F_{ab}` between the `G_0`-components of `u` and `v`. -/
def parallelClass (G0 : SimpleGraph V) (u v : V) : Set (Sym2 V) :=
  { e : Sym2 V | ∃ x y : V, e = s(x, y) ∧
    s(G0.connectedComponentMk x, G0.connectedComponentMk y) =
      s(G0.connectedComponentMk u, G0.connectedComponentMk v) }

/-- Parallel-deleted through-`e` distance floor `h_{e, F_{ab}}^{min}(k)` (Theorem 4a). -/
noncomputable def polyThroughMinParDel (GH G0 : SimpleGraph V) (u v : V) (k : Sym2 V) : ℕ∞ :=
  let GHp := GH.deleteEdges (parallelClass G0 u v)
  Sym2.lift ⟨fun x y =>
    min (GHp.edist x u + 1 + GHp.edist v y) (GHp.edist x v + 1 + GHp.edist u y),
    fun x y => by
      dsimp only
      rw [SimpleGraph.edist_comm (u := y) (v := u), SimpleGraph.edist_comm (u := v) (v := x),
          SimpleGraph.edist_comm (u := y) (v := v), SimpleGraph.edist_comm (u := u) (v := x),
          min_comm]
      congr 1 <;> ac_rfl⟩ k

/-- Component-pair cross-weight `W_{ij}^{(e)}` for Theorem 4a. -/
noncomputable def compCrossWeight (P : DemandPrior V) (GH G0 : SimpleGraph V) (u v : V)
    (w : ℝ → ℝ) (i j : G0.ConnectedComponent) : ℝ :=
  letI := Classical.decEq G0.ConnectedComponent
  let κPair : Sym2 V → Sym2 G0.ConnectedComponent :=
    Sym2.lift ⟨fun x y => s(G0.connectedComponentMk x, G0.connectedComponentMk y),
      fun _ _ => Sym2.eq_swap⟩
  ∑ k ∈ P.Ω.filter (fun k => κPair k = s(i, j)),
    P.π k * evalExt w (polyThroughMinParDel GH G0 u v k)

lemma compCrossWeight_symm (P : DemandPrior V) (GH G0 : SimpleGraph V) (u v : V)
    (w : ℝ → ℝ) (i j : G0.ConnectedComponent) :
    P.compCrossWeight GH G0 u v w i j = P.compCrossWeight GH G0 u v w j i := by
  unfold compCrossWeight; rw [Sym2.eq_swap]

/-- Bipartite cut reconnection ceiling `Γ̂_{bip}^{rec}(e)` (Theorem 4a). -/
noncomputable def bipRecCeiling [Fintype V] (P : DemandPrior V)
    (GH G0 : SimpleGraph V) (u v : V) (w : ℝ → ℝ) : ℝ :=
  letI := Classical.decEq G0.ConnectedComponent
  letI := Fintype.ofFinite G0.ConnectedComponent
  if G0.edist u v < ⊤ then 0
  else
    let a := G0.connectedComponentMk u
    let b := G0.connectedComponentMk v
    let W := P.compCrossWeight GH G0 u v w
    let rest := (Finset.univ.erase a).erase b
    let restPairs : Finset (Sym2 G0.ConnectedComponent) :=
      (rest ×ˢ rest).image (fun p => s(p.1, p.2)) |>.filter (fun p => ¬ p.IsDiag)
    let Wpair : Sym2 G0.ConnectedComponent → ℝ :=
      Sym2.lift ⟨W, P.compCrossWeight_symm GH G0 u v w⟩
    W a b + (∑ c ∈ rest, max (W a c) (W b c)) +
      topKSum restPairs Wpair ((Fintype.card G0.ConnectedComponent - 2) ^ 2 / 4)

/-- **Theorem 4a (Forbidden Parallel Class & Bipartite Cut Reconnection Ceiling)**:
For every edge `e = {u, v}` of `GH` and every reconnection state `G_0 ≤ G ≤ GH - e` (`G.edist u v = ⊤`):
1. `G ≤ GH.deleteEdges (parallelClass G0 u v)` (no parallel edge in `F_{ab}` can be present!).
2. `P.repairGain G (addEdge G u v) w ≤ P.bipRecCeiling GH G0 u v w`.
3. Universal domination over `prop:poly_sandwich`:
   `P.bipRecCeiling GH G0 u v w ≤ P.recBudget GH G0 w`, AND if `e` is a bridge of `GH`,
   `P.bipRecCeiling GH G0 u v w ≤ ∑ k ∈ P.Ω.filter (fun k => pairDist (GH.deleteEdges {s(u, v)}) k = ⊤), P.π k * evalExt w (pairDist GH k)`. -/
theorem forbidden_parallel_class_and_bip_rec
    [Fintype V] (P : DemandPrior V) {GH G0 G : SimpleGraph V} {u v : V}
    (hGH_adj : GH.Adj u v) (hG0G : G0 ≤ G) (hGGHe : G ≤ GH.deleteEdges {s(u, v)})
    (hinf : G.edist u v = ⊤)
    {w : ℝ → ℝ} (hw_anti : Antitone (fun m : ℕ => w (m : ℝ)))
    (hw_nn : ∀ m : ℕ, 0 ≤ w (m : ℝ)) :
    G ≤ GH.deleteEdges (parallelClass G0 u v) ∧
    P.repairGain G (addEdge G u v) w ≤ P.bipRecCeiling GH G0 u v w ∧
    P.bipRecCeiling GH G0 u v w ≤ P.recBudget GH G0 w ∧
    ((GH.deleteEdges {s(u, v)}).edist u v = ⊤ →
      P.bipRecCeiling GH G0 u v w ≤
        ∑ k ∈ P.Ω.filter (fun k => pairDist (GH.deleteEdges {s(u, v)}) k = ⊤),
          P.π k * evalExt w (pairDist GH k)) := by
  classical
  letI := Fintype.ofFinite G0.ConnectedComponent
  have huv : u ≠ v := hGH_adj.ne
  set Ge := addEdge G u v
  set GHp := GH.deleteEdges (parallelClass G0 u v)
  set κ := G0.connectedComponentMk
  set a := κ u
  set b := κ v
  have hnot_uv_G : ¬ G.Reachable u v := fun hr => (SimpleGraph.edist_ne_top_iff_reachable.mpr hr) hinf
  have hG0_inf : G0.edist u v = ⊤ := top_unique (by rw [← hinf]; exact edist_anti_graph hG0G u v)
  have hne_ab : a ≠ b := fun h => hnot_uv_G ((SimpleGraph.ConnectedComponent.exact h).mono hG0G)
  -- (1) `G ≤ GHp`
  have hG_le_GHp : G ≤ GHp := by
    intro x y hxy
    refine SimpleGraph.deleteEdges_adj.mpr ⟨(SimpleGraph.deleteEdges_le _ (hGGHe hxy)), ?_⟩
    rintro ⟨x', y', heq, hκeq⟩
    have hxy_r : G.Reachable x' y' := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy.reachable
      · exact hxy.symm.reachable
    rcases Sym2.eq_iff.mp hκeq with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · have hux : G.Reachable u x' := (SimpleGraph.ConnectedComponent.exact hx'.symm).mono hG0G
      have hyv : G.Reachable y' v := (SimpleGraph.ConnectedComponent.exact hy').mono hG0G
      exact hnot_uv_G (hux.trans (hxy_r.trans hyv))
    · have hux : G.Reachable u y' := (SimpleGraph.ConnectedComponent.exact hy'.symm).mono hG0G
      have hyv : G.Reachable x' v := (SimpleGraph.ConnectedComponent.exact hx').mono hG0G
      exact hnot_uv_G (hux.trans (hxy_r.symm.trans hyv))
  -- Helper: `κPair` and `W`
  let κPair : Sym2 V → Sym2 G0.ConnectedComponent :=
    Sym2.lift ⟨fun x y => s(κ x, κ y), fun _ _ => Sym2.eq_swap⟩
  let W := P.compCrossWeight GH G0 u v w
  let rest := (Finset.univ.erase a).erase b
  let restPairs : Finset (Sym2 G0.ConnectedComponent) :=
    ((rest ×ˢ rest).image (fun p => s(p.1, p.2))).filter (fun p => ¬ p.IsDiag)
  let Wpair : Sym2 G0.ConnectedComponent → ℝ :=
    Sym2.lift ⟨W, P.compCrossWeight_symm GH G0 u v w⟩
  have hW_nn : ∀ i j, 0 ≤ W i j := fun i j =>
    Finset.sum_nonneg fun k hk => mul_nonneg (P.π_nonneg (Finset.mem_filter.mp hk).1)
      (by cases polyThroughMinParDel GH G0 u v k with | top => exact le_rfl | coe n => exact hw_nn n)
  -- Helper: `evalExt w (polyThroughMinParDel GH G0 u v k) ≤ evalExt w (pairDist GH k)`
  have hpar_ge_GH : ∀ k, pairDist GH k ≤ polyThroughMinParDel GH G0 u v k := by
    intro k
    induction k using Sym2.ind with
    | _ x y =>
      simp only [pairDist_mk, polyThroughMinParDel]
      have hGHp_le : GHp ≤ GH := SimpleGraph.deleteEdges_le _
      have h1 : GH.edist u v ≤ 1 := by simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hGH_adj .nil)
      have h2 : GH.edist v u ≤ 1 := by rw [SimpleGraph.edist_comm]; exact h1
      refine le_min ?_ ?_
      · calc GH.edist x y ≤ GH.edist x u + GH.edist u y := SimpleGraph.edist_triangle
          _ ≤ GH.edist x u + (GH.edist u v + GH.edist v y) := by gcongr; exact SimpleGraph.edist_triangle
          _ ≤ GH.edist x u + (1 + GH.edist v y) := by gcongr
          _ = GH.edist x u + 1 + GH.edist v y := by ac_rfl
          _ ≤ GHp.edist x u + 1 + GHp.edist v y :=
                add_le_add (add_le_add (edist_anti_graph hGHp_le x u) le_rfl) (edist_anti_graph hGHp_le v y)
      · calc GH.edist x y ≤ GH.edist x v + GH.edist v y := SimpleGraph.edist_triangle
          _ ≤ GH.edist x v + (GH.edist v u + GH.edist u y) := by gcongr; exact SimpleGraph.edist_triangle
          _ ≤ GH.edist x v + (1 + GH.edist u y) := by gcongr
          _ = GH.edist x v + 1 + GH.edist u y := by ac_rfl
          _ ≤ GHp.edist x v + 1 + GHp.edist u y :=
                add_le_add (add_le_add (edist_anti_graph hGHp_le x v) le_rfl) (edist_anti_graph hGHp_le u y)
  -- (2) Soundness: `repairGain G Ge w ≤ bipRecCeiling GH G0 u v w`
  have hsound : P.repairGain G Ge w ≤ P.bipRecCeiling GH G0 u v w := by
    have hrec_eq : P.repairGain G Ge w = P.recGain G Ge w :=
      (P.single_edge_gain_dichotomy G huv w).1 hinf |>.2
    rw [hrec_eq]
    unfold bipRecCeiling; rw [if_neg (by rw [hG0_inf]; exact lt_irrefl ⊤)]
    -- Partition `G0.ConnectedComponent` into `IA` (`G`-reachable from `u`) and `IB` (`G`-reachable from `v`).
    let IA : Finset G0.ConnectedComponent := Finset.univ.filter (fun c => ∃ x, κ x = c ∧ G.Reachable x u)
    let IB : Finset G0.ConnectedComponent := Finset.univ.filter (fun c => ∃ y, κ y = c ∧ G.Reachable y v)
    have hIA_IB_disj : Disjoint IA IB := by
      rw [Finset.disjoint_left]; intro c h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨x, hx, hxu⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨y, hy, hyv⟩
      have hxy : G.Reachable x y := (SimpleGraph.ConnectedComponent.exact (hx.trans hy.symm)).mono hG0G
      exact hnot_uv_G (hxu.symm.trans (hxy.trans hyv))
    have ha_IA : a ∈ IA := Finset.mem_filter.mpr ⟨Finset.mem_univ a, u, rfl, SimpleGraph.Reachable.refl _⟩
    have hb_IB : b ∈ IB := Finset.mem_filter.mpr ⟨Finset.mem_univ b, v, rfl, SimpleGraph.Reachable.refl _⟩
    -- Every `k ∈ newlyConnected G Ge` has `κPair k = s(i, j)` for some `i ∈ IA, j ∈ IB` and
    -- `polyThroughMinParDel GH G0 u v k ≤ pairDist Ge k`.
    let crossPairs : Finset (Sym2 G0.ConnectedComponent) := (IA ×ˢ IB).image (fun p => s(p.1, p.2))
    have hnc_sub : P.newlyConnected G Ge ⊆
        crossPairs.biUnion (fun cp => P.Ω.filter (fun k => κPair k = cp)) := by
      intro k hk
      have hkΩ := (Finset.mem_filter.mp hk).1
      have htopG := (Finset.mem_filter.mp hk).2.1
      have hfinGe := (Finset.mem_filter.mp hk).2.2
      induction k using Sym2.ind with
      | _ x y =>
        simp only [pairDist_mk] at htopG hfinGe
        rw [single_edge_edist_update G huv x y, htopG, min_eq_right le_top] at hfinGe
        rcases min_lt_iff.mp hfinGe with h1 | h2
        · have hxu : G.Reachable x u := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by simp [ht] at h1
          have hvy : G.Reachable v y := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by simp [ht] at h1
          refine Finset.mem_biUnion.mpr ⟨s(κ x, κ y), ?_, Finset.mem_filter.mpr ⟨hkΩ, rfl⟩⟩
          exact Finset.mem_image.mpr ⟨(κ x, κ y),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl, hxu⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, rfl, hvy.symm⟩⟩, rfl⟩
        · have hxv : G.Reachable x v := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by simp [ht] at h2
          have huy : G.Reachable u y := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by simp [ht] at h2
          refine Finset.mem_biUnion.mpr ⟨s(κ y, κ x), ?_, Finset.mem_filter.mpr ⟨hkΩ, Sym2.eq_swap⟩⟩
          exact Finset.mem_image.mpr ⟨(κ y, κ x),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, rfl, huy.symm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl, hxv⟩⟩, rfl⟩
    have hterm_le : ∀ k ∈ P.newlyConnected G Ge,
        P.π k * evalExt w (pairDist Ge k) ≤ P.π k * evalExt w (polyThroughMinParDel GH G0 u v k) := by
      intro k hk
      have hkΩ := (Finset.mem_filter.mp hk).1
      have htopG := (Finset.mem_filter.mp hk).2.1
      have hfinGe := (Finset.mem_filter.mp hk).2.2
      have hle_d : polyThroughMinParDel GH G0 u v k ≤ pairDist Ge k := by
        induction k using Sym2.ind with
        | _ x y =>
          simp only [pairDist_mk, polyThroughMinParDel] at htopG ⊢
          rw [single_edge_edist_update G huv x y, htopG, min_eq_right le_top]
          exact min_le_min
            (add_le_add (add_le_add_left (edist_anti_graph hG_le_GHp x u) 1) (edist_anti_graph hG_le_GHp v y))
            (add_le_add (add_le_add_left (edist_anti_graph hG_le_GHp x v) 1) (edist_anti_graph hG_le_GHp u y))
      have hw_le : evalExt w (pairDist Ge k) ≤ evalExt w (polyThroughMinParDel GH G0 u v k) := by
        obtain ⟨d1, hd1⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hfinGe)
        obtain ⟨d0, hd0⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hle_d hfinGe))
        rw [← hd1, ← hd0, evalExt_nat, evalExt_nat]
        exact hw_anti (ENat.natCast_le_natCast.mp (by rw [hd0, hd1]; exact hle_d))
      exact mul_le_mul_of_nonneg_left hw_le (P.π_nonneg hkΩ)
    have hdisj_fibers : Set.PairwiseDisjoint (crossPairs : Set (Sym2 G0.ConnectedComponent))
        (fun cp => P.Ω.filter (fun k => κPair k = cp)) := by
      intro cp₁ _ cp₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro k h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hrec_le_cross : P.recGain G Ge w ≤ ∑ cp ∈ crossPairs, Wpair cp := by
      unfold recGain
      refine le_trans (Finset.sum_le_sum hterm_le) ?_
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hnc_sub fun k hk _ =>
        mul_nonneg (P.π_nonneg (Finset.mem_biUnion.mp hk |>.choose_spec.2 |> Finset.mem_filter.mp |>.1))
          (by cases polyThroughMinParDel GH G0 u v k with | top => exact le_rfl | coe n => exact hw_nn n)) ?_
      rw [Finset.sum_biUnion hdisj_fibers]
      refine Finset.sum_le_sum fun cp _ => ?_
      induction cp using Sym2.ind with
      | _ i j => exact le_rfl
    -- Decompose `crossPairs` into `{s(a, b)}`, `{s(a, j) | j ∈ IB'}`, `{s(i, b) | i ∈ IA'}`, and `E' ⊆ restPairs`!
    let IA' := IA.erase a
    let IB' := IB.erase b
    have hIA'_sub : IA' ⊆ rest := fun c hc =>
      Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hIA_IB_disj (Finset.mem_of_mem_erase hc) (h ▸ hb_IB),
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hc).1, Finset.mem_univ c⟩⟩
    have hIB'_sub : IB' ⊆ rest := fun c hc =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hc).1,
        Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hIA_IB_disj (h ▸ ha_IA) (Finset.mem_of_mem_erase hc),
          Finset.mem_univ c⟩⟩
    have hdisj' : Disjoint IA' IB' := hIA_IB_disj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    let E' : Finset (Sym2 G0.ConnectedComponent) := (IA' ×ˢ IB').image (fun p => s(p.1, p.2))
    have hE'_sub : E' ⊆ restPairs := by
      intro cp hcp
      rcases Finset.mem_image.mp hcp with ⟨⟨i, j⟩, hij, rfl⟩
      rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(i, j),
        Finset.mem_product.mpr ⟨hIA'_sub hi, hIB'_sub hj⟩, rfl⟩, ?_⟩
      rw [Sym2.mk_isDiag_iff]
      exact fun h => Finset.disjoint_left.mp hdisj' hi (h ▸ hj)
    have hE'_card : E'.card ≤ (Fintype.card G0.ConnectedComponent - 2) ^ 2 / 4 := by
      have h1 : E'.card ≤ IA'.card * IB'.card :=
        le_trans Finset.card_image_le (by rw [Finset.card_product])
      have h2 : IA'.card + IB'.card ≤ Fintype.card G0.ConnectedComponent - 2 := by
        rw [← Finset.card_union_of_disjoint hdisj']
        have hsub_rest : IA' ∪ IB' ⊆ rest := Finset.union_subset hIA'_sub hIB'_sub
        have hrest_card : rest.card = Fintype.card G0.ConnectedComponent - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
        exact le_trans (Finset.card_le_card hsub_rest) (le_of_eq hrest_card)
      have h3 : 4 * (IA'.card * IB'.card) ≤ (IA'.card + IB'.card) ^ 2 := by
        have hsq : ((IA'.card : ℤ) - (IB'.card : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
        have hz : 4 * ((IA'.card : ℤ) * (IB'.card : ℤ)) ≤ ((IA'.card : ℤ) + (IB'.card : ℤ)) ^ 2 := by nlinarith
        exact_mod_cast hz
      have h4 : (IA'.card + IB'.card) ^ 2 ≤ (Fintype.card G0.ConnectedComponent - 2) ^ 2 :=
        Nat.pow_le_pow_left h2 2
      omega
    -- Bound `∑ cp ∈ crossPairs, Wpair cp`:
    have hcross_sub : crossPairs ⊆
        insert s(a, b) ((IB'.image (fun j => s(a, j))) ∪ (IA'.image (fun i => s(i, b))) ∪ E') := by
      intro cp hcp
      rcases Finset.mem_image.mp hcp with ⟨⟨i, j⟩, hij, rfl⟩
      rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
      by_cases hia : i = a
      · subst hia
        by_cases hjb : j = b
        · subst hjb; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjb, hj⟩, rfl⟩)))
      · by_cases hjb : j = b
        · subst hjb
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hia, hi⟩, rfl⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
              ⟨Finset.mem_erase.mpr ⟨hia, hi⟩, Finset.mem_erase.mpr ⟨hjb, hj⟩⟩, rfl⟩))
    have hWpair_nn : ∀ cp, 0 ≤ Wpair cp := fun cp => by
      induction cp using Sym2.ind with | _ i j => exact hW_nn i j
    have hsum_cross : ∑ cp ∈ crossPairs, Wpair cp
        ≤ W a b + (∑ j ∈ IB', W a j) + (∑ i ∈ IA', W b i) + ∑ cp ∈ E', Wpair cp := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcross_sub fun cp _ _ => hWpair_nn cp) ?_
      have hins_le : ∑ cp ∈ insert s(a, b) ((IB'.image (fun j => s(a, j))) ∪ (IA'.image (fun i => s(i, b))) ∪ E'), Wpair cp
          ≤ Wpair s(a, b) + ∑ cp ∈ (IB'.image (fun j => s(a, j))) ∪ (IA'.image (fun i => s(i, b))) ∪ E', Wpair cp := by
        by_cases hm : s(a, b) ∈ (IB'.image (fun j => s(a, j))) ∪ (IA'.image (fun i => s(i, b))) ∪ E'
        · rw [Finset.insert_eq_of_mem hm]; linarith [hWpair_nn s(a, b)]
        · rw [Finset.sum_insert hm]
      refine le_trans hins_le ?_
      have hsum_union_le : ∀ s₁ s₂ : Finset (Sym2 G0.ConnectedComponent),
          ∑ cp ∈ s₁ ∪ s₂, Wpair cp ≤ ∑ cp ∈ s₁, Wpair cp + ∑ cp ∈ s₂, Wpair cp := fun s₁ s₂ => by
        have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := Wpair)
        have hnn : 0 ≤ ∑ cp ∈ s₁ ∩ s₂, Wpair cp := Finset.sum_nonneg fun cp _ => hWpair_nn cp
        linarith
      have hU1 := hsum_union_le (IB'.image (fun j => s(a, j)) ∪ IA'.image (fun i => s(i, b))) E'
      have hU2 := hsum_union_le (IB'.image (fun j => s(a, j))) (IA'.image (fun i => s(i, b)))
      have hIB_sum : ∑ cp ∈ IB'.image (fun j => s(a, j)), Wpair cp ≤ ∑ j ∈ IB', W a j :=
        Finset.sum_image_le_of_nonneg fun cp _ => hWpair_nn cp
      have hIA_sum : ∑ cp ∈ IA'.image (fun i => s(i, b)), Wpair cp ≤ ∑ i ∈ IA', W b i := by
        refine le_trans (Finset.sum_image_le_of_nonneg fun cp _ => hWpair_nn cp) ?_
        exact le_of_eq (Finset.sum_congr rfl fun i _ => P.compCrossWeight_symm GH G0 u v w i b)
      change W a b + _ ≤ _
      linarith
    have hmid : (∑ j ∈ IB', W a j) + (∑ i ∈ IA', W b i) ≤ ∑ c ∈ rest, max (W a c) (W b c) := by
      have h1 : ∑ j ∈ IB', W a j ≤ ∑ j ∈ IB', max (W a j) (W b j) :=
        Finset.sum_le_sum fun j _ => le_max_left _ _
      have h2 : ∑ i ∈ IA', W b i ≤ ∑ i ∈ IA', max (W a i) (W b i) :=
        Finset.sum_le_sum fun i _ => le_max_right _ _
      have h3 : ∑ c ∈ IB' ∪ IA', max (W a c) (W b c) ≤ ∑ c ∈ rest, max (W a c) (W b c) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hIB'_sub hIA'_sub)
          fun c _ _ => le_trans (hW_nn a c) (le_max_left _ _)
      rw [Finset.sum_union hdisj'.symm] at h3
      linarith
    have hE'_le_top : ∑ cp ∈ E', Wpair cp
        ≤ topKSum restPairs Wpair ((Fintype.card G0.ConnectedComponent - 2) ^ 2 / 4) := by
      -- Prove `(((c0 - 2) ^ 2) / 4) ≤ restPairs.card` by clean induction on `S : Finset _`.
      set Kcap := (Fintype.card G0.ConnectedComponent - 2) ^ 2 / 4
      have hcard_pairs : ∀ S : Finset G0.ConnectedComponent,
          2 * (((S ×ˢ S).image (fun p => s(p.1, p.2))).filter (fun p => ¬ p.IsDiag)).card
            = S.card * (S.card - 1) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          set Ps := ((s ×ˢ s).image (fun p => s(p.1, p.2))).filter (fun p => ¬ p.IsDiag)
          set Pxs := (((insert x s ×ˢ insert x s).image (fun p => s(p.1, p.2))).filter (fun p => ¬ p.IsDiag))
          set New := s.image (fun y => s(x, y))
          have hdisj_N : Disjoint Ps New := by
            rw [Finset.disjoint_left]; intro cp h1 h2
            rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨⟨i, j⟩, hij, hcp1⟩
            rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
            rcases Finset.mem_image.mp h2 with ⟨y, _, hcp2⟩
            have heq : s(x, y) = s(i, j) := hcp2.trans hcp1.symm
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hx hi
            · exact hx hj
          have hunion_eq : Pxs = Ps ∪ New := by
            ext cp; simp only [Pxs, Ps, New, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
              Finset.mem_product, Finset.mem_insert]
            constructor
            · rintro ⟨⟨⟨i, j⟩, ⟨hi, hj⟩, hcp⟩, hnd⟩
              dsimp only at hi hj hcp
              subst hcp
              rcases hi with rfl | hi <;> rcases hj with rfl | hj
              · rw [Sym2.mk_isDiag_iff] at hnd; exact False.elim (hnd rfl)
              · exact Or.inr ⟨j, hj, rfl⟩
              · exact Or.inr ⟨i, hi, Sym2.eq_swap⟩
              · exact Or.inl ⟨⟨(i, j), ⟨hi, hj⟩, rfl⟩, hnd⟩
            · rintro (⟨⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩, hnd⟩ | ⟨y, hy, rfl⟩)
              · exact ⟨⟨(i, j), ⟨Or.inr hi, Or.inr hj⟩, rfl⟩, hnd⟩
              · refine ⟨⟨(x, y), ⟨Or.inl rfl, Or.inr hy⟩, rfl⟩, ?_⟩
                rw [Sym2.mk_isDiag_iff]; exact fun h => hx (h ▸ hy)
          have hNew_card : New.card = s.card := by
            refine Finset.card_image_of_injOn fun y₁ _ y₂ _ h => ?_
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
            · exact h2
            · rw [← h1, h2]
          rw [hunion_eq, Finset.card_union_of_disjoint hdisj_N, hNew_card, Finset.card_insert_of_notMem hx]
          have hmul : (s.card + 1) * s.card = s.card * (s.card - 1) + 2 * s.card := by
            cases hc : s.card with
            | zero => simp
            | succ k => simp [Nat.add_sub_cancel]; ring
          simpa [Nat.add_sub_cancel] using (by omega : 2 * (Ps.card + s.card) = (s.card + 1) * s.card)
      have hK_le_rest : Kcap ≤ restPairs.card := by
        have hrest_card : rest.card = Fintype.card G0.ConnectedComponent - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
        have h2rp : 2 * restPairs.card = rest.card * (rest.card - 1) := hcard_pairs rest
        rw [hrest_card] at h2rp
        set t := Fintype.card G0.ConnectedComponent - 2
        have h4 : t ^ 2 / 4 ≤ restPairs.card := by
          by_cases ht : t = 0
          · rw [ht]; omega
          · by_cases ht1 : t = 1
            · rw [ht1]; omega
            · have ht2 : 2 ≤ t := by omega
              have hle : t ^ 2 ≤ 2 * (t * (t - 1)) := by
                have hz : (t : ℤ) ^ 2 ≤ 2 * ((t : ℤ) * ((t : ℤ) - 1)) := by nlinarith
                have hcast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
                have hz' : ((t ^ 2 : ℕ) : ℤ) ≤ ((2 * (t * (t - 1)) : ℕ) : ℤ) := by
                  push_cast [hcast]; exact hz
                exact_mod_cast hz'
              omega
        exact h4
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (s := restPairs \ E') (n := Kcap - E'.card)
        (by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE'_sub]; omega)
      let T := E' ∪ A
      have hdisj_EA : Disjoint E' A := Finset.disjoint_sdiff.mono_right hAsub
      have hE'T : E' ⊆ T := Finset.subset_union_left
      have hTsub : T ⊆ restPairs := Finset.union_subset hE'_sub (hAsub.trans Finset.sdiff_subset)
      have hTcard : T.card = Kcap := by rw [Finset.card_union_of_disjoint hdisj_EA, hAcard]; omega
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hE'T fun cp _ _ => hWpair_nn cp) ?_
      simpa [hTcard] using sum_subset_le_topKSum hTsub Wpair
    linarith
  -- (3) & (4) Domination over `recBudget` and bridge ceiling!
  -- First show `bipRecCeiling ≤ ∑_{cp ∈ allCross} Wpair cp` where `allCross` has all non-diag component pairs.
  have hbip_le_all : P.bipRecCeiling GH G0 u v w
      ≤ ∑ k ∈ P.Ω.filter (fun k => pairDist G0 k = ⊤),
          P.π k * evalExt w (polyThroughMinParDel GH G0 u v k) := by
    unfold bipRecCeiling; rw [if_neg (by rw [hG0_inf]; exact lt_irrefl ⊤)]
    let allNonDiag : Finset (Sym2 G0.ConnectedComponent) :=
      ((Finset.univ ×ˢ Finset.univ).image (fun p : G0.ConnectedComponent × G0.ConnectedComponent =>
        s(p.1, p.2))).filter (fun p => ¬ p.IsDiag)
    -- Choose maximizing `S_top ⊆ restPairs` for `topKSum` (or `∅` if empty).
    have htop_le : topKSum restPairs Wpair ((Fintype.card G0.ConnectedComponent - 2) ^ 2 / 4)
        ≤ ∑ cp ∈ restPairs, Wpair cp := by
      unfold topKSum; split_ifs with hne
      · refine Finset.sup'_le hne _ fun S hS =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powersetCard.mp hS).1
            fun cp _ _ => by induction cp using Sym2.ind with | _ i j => exact hW_nn i j
      · exact Finset.sum_nonneg fun cp _ => by
          induction cp using Sym2.ind with | _ i j => exact hW_nn i j
    have hmid_le : ∑ c ∈ rest, max (W a c) (W b c)
        ≤ (∑ c ∈ rest, W a c) + ∑ c ∈ rest, W b c := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ => by
        rcases le_total (W a c) (W b c) with h | h
        · rw [max_eq_right h]; linarith [hW_nn a c]
        · rw [max_eq_left h]; linarith [hW_nn b c]
    -- The four sets `{s(a,b)}`, `{s(a,c) | c ∈ rest}`, `{s(b,c) | c ∈ rest}`, `restPairs` are pairwise disjoint
    -- subsets of `allNonDiag`!
    let Sa := rest.image (fun c => s(a, c))
    let Sb := rest.image (fun c => s(b, c))
    have hSa_sum : ∑ cp ∈ Sa, Wpair cp = ∑ c ∈ rest, W a c := by
      refine Finset.sum_image (f := Wpair) (g := fun c => s(a, c)) ?_
      intro c₁ _ c₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · rw [← h1, h2]
    have hSb_sum : ∑ cp ∈ Sb, Wpair cp = ∑ c ∈ rest, W b c := by
      refine Finset.sum_image (f := Wpair) (g := fun c => s(b, c)) ?_
      intro c₁ _ c₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · rw [← h1, h2]
    have hd_ab_Sa : s(a, b) ∉ Sa := by
      intro h; rcases Finset.mem_image.mp h with ⟨c, hc, heq⟩
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hcb h2
      · exact hne_ab h1
    have hd_ab_Sb : s(a, b) ∉ Sb := by
      intro h; rcases Finset.mem_image.mp h with ⟨c, hc, heq⟩
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne_ab h1.symm
      · exact hca h2
    have hd_ab_rp : s(a, b) ∉ restPairs := by
      intro h
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h).1 with ⟨⟨i, j⟩, hij, heq⟩
      have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_product.mp hij).1).2).1
      have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_product.mp hij).2).2).1
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hia h1
      · exact hja h2
    have hd_Sa_Sb : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]; intro cp h1 h2
      rcases Finset.mem_image.mp h1 with ⟨c₁, hc₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨c₂, hc₂, heq⟩
      have hc₂a : c₂ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc₂).2).1
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne_ab h1.symm
      · exact hc₂a h2
    have hd_Sa_rp : Disjoint Sa restPairs := by
      rw [Finset.disjoint_left]; intro cp h1 h2
      rcases Finset.mem_image.mp h1 with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨⟨i, j⟩, hij, heq⟩
      have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_product.mp hij).1).2).1
      have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_product.mp hij).2).2).1
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hia h1
      · exact hja h2
    have hd_Sb_rp : Disjoint Sb restPairs := by
      rw [Finset.disjoint_left]; intro cp h1 h2
      rcases Finset.mem_image.mp h1 with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨⟨i, j⟩, hij, heq⟩
      have hib : i ≠ b := (Finset.mem_erase.mp (Finset.mem_product.mp hij).1).1
      have hjb : j ≠ b := (Finset.mem_erase.mp (Finset.mem_product.mp hij).2).1
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hib h1
      · exact hjb h2
    let U := insert s(a, b) (Sa ∪ Sb ∪ restPairs)
    have hU_sub : U ⊆ allNonDiag := by
      intro cp hcp
      simp only [U, Finset.mem_insert, Finset.mem_union] at hcp
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · induction cp using Sym2.ind with
        | _ i j => exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
      · rcases hcp with rfl | ((h | h) | h)
        · rw [Sym2.mk_isDiag_iff]; exact hne_ab
        · rcases Finset.mem_image.mp h with ⟨c, hc, rfl⟩
          have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          rw [Sym2.mk_isDiag_iff]; exact hca.symm
        · rcases Finset.mem_image.mp h with ⟨c, hc, rfl⟩
          have hcb := (Finset.mem_erase.mp hc).1
          rw [Sym2.mk_isDiag_iff]; exact hcb.symm
        · exact (Finset.mem_filter.mp h).2
    have hU_sum : ∑ cp ∈ U, Wpair cp = W a b + (∑ c ∈ rest, W a c) + (∑ c ∈ rest, W b c) + ∑ cp ∈ restPairs, Wpair cp := by
      have hnotU : s(a, b) ∉ Sa ∪ Sb ∪ restPairs := by
        simp [hd_ab_Sa, hd_ab_Sb, hd_ab_rp]
      rw [Finset.sum_insert hnotU, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_Sa_rp, hd_Sb_rp⟩),
        Finset.sum_union hd_Sa_Sb, hSa_sum, hSb_sum]
      change W a b + _ = _
      ring
    have hall_eq : ∑ cp ∈ allNonDiag, Wpair cp
        = ∑ k ∈ P.Ω.filter (fun k => pairDist G0 k = ⊤),
            P.π k * evalExt w (polyThroughMinParDel GH G0 u v k) := by
      have hdisj_all : Set.PairwiseDisjoint (allNonDiag : Set (Sym2 G0.ConnectedComponent))
          (fun cp => P.Ω.filter (fun k => κPair k = cp)) := by
        intro cp₁ _ cp₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro k h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hbiU_eq : allNonDiag.biUnion (fun cp => P.Ω.filter (fun k => κPair k = cp))
          = P.Ω.filter (fun k => pairDist G0 k = ⊤) := by
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨cp, hcp, hkΩ, rfl⟩
          refine ⟨hkΩ, ?_⟩
          induction k using Sym2.ind with
          | _ x y =>
            have hnd : κ x ≠ κ y := by
              have := (Finset.mem_filter.mp hcp).2
              simpa [κPair, Sym2.mk_isDiag_iff] using this
            exact SimpleGraph.edist_eq_top_of_not_reachable fun hr =>
              hnd (SimpleGraph.ConnectedComponent.eq.mpr hr)
        · rintro ⟨hkΩ, htop⟩
          refine ⟨κPair k, ?_, hkΩ, rfl⟩
          induction k using Sym2.ind with
          | _ x y =>
            have hnd : κ x ≠ κ y := fun h =>
              (SimpleGraph.edist_ne_top_iff_reachable.mpr (SimpleGraph.ConnectedComponent.exact h)) htop
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨(κ x, κ y), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩,
              by simpa [κPair, Sym2.mk_isDiag_iff] using hnd⟩
      rw [← hbiU_eq, Finset.sum_biUnion hdisj_all]
      refine Finset.sum_congr rfl fun cp _ => ?_
      induction cp using Sym2.ind with | _ i j => rfl
    have hU_le_all : ∑ cp ∈ U, Wpair cp ≤ ∑ cp ∈ allNonDiag, Wpair cp :=
      Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun cp _ _ => by
        induction cp using Sym2.ind with | _ i j => exact hW_nn i j
    linarith
  have hle_recBudget : P.bipRecCeiling GH G0 u v w ≤ P.recBudget GH G0 w := by
    refine le_trans hbip_le_all ?_
    unfold recBudget
    refine Finset.sum_le_sum fun k hk => ?_
    have hkΩ := (Finset.mem_filter.mp hk).1
    have hd := hpar_ge_GH k
    have hw_le : evalExt w (polyThroughMinParDel GH G0 u v k) ≤ evalExt w (pairDist GH k) := by
      cases h1 : polyThroughMinParDel GH G0 u v k with
      | top =>
        simp only [evalExt_top]
        cases pairDist GH k with | top => exact le_rfl | coe n => exact hw_nn n
      | coe n =>
        rw [h1] at hd
        cases h2 : pairDist GH k with
        | top => rw [h2] at hd; exact (ENat.natCast_ne_top n (top_unique hd)).elim
        | coe m => rw [h2] at hd; exact hw_anti (ENat.natCast_le_natCast.mp hd)
    exact mul_le_mul_of_nonneg_left hw_le (P.π_nonneg hkΩ)
  refine ⟨hG_le_GHp, hsound, hle_recBudget, ?_⟩
  intro hbridge
  refine le_trans hbip_le_all ?_
  -- When `e` is a bridge of `GH`, every `k` with `pairDist (GH - e) k < ⊤` has `polyThroughMinParDel = ⊤`!
  set GHe := GH.deleteEdges {s(u, v)}
  have hGHp_le_GHe : GHp ≤ GHe := by
    intro x y hxy
    have hxy' := SimpleGraph.deleteEdges_adj.mp hxy
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy'.1, fun hmem => hxy'.2 ?_⟩
    have hpair : s(x, y) = s(u, v) := hmem
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x, y, rfl, rfl⟩
    · exact ⟨x, y, rfl, Sym2.eq_swap⟩
  have hnot_uv_He : ¬ GHe.Reachable u v := fun hr =>
    (SimpleGraph.edist_ne_top_iff_reachable.mpr hr) hbridge
  have hzero_conn : ∀ k ∈ P.Ω.filter (fun k => pairDist G0 k = ⊤),
      pairDist GHe k ≠ ⊤ → P.π k * evalExt w (polyThroughMinParDel GH G0 u v k) = 0 := by
    intro k _ hne_top
    suffices htop_p : polyThroughMinParDel GH G0 u v k = ⊤ by rw [htop_p, evalExt_top, mul_zero]
    induction k using Sym2.ind with
    | _ x y =>
      have hxy_He : GHe.Reachable x y := SimpleGraph.edist_ne_top_iff_reachable.mp hne_top
      change min (GHp.edist x u + 1 + GHp.edist v y) (GHp.edist x v + 1 + GHp.edist u y) = ⊤
      by_contra hlt_top
      have hlt := lt_top_iff_ne_top.mpr hlt_top
      rcases min_lt_iff.mp hlt with h1 | h2
      · have hxu : GHp.Reachable x u := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by simp [ht] at h1
        have hvy : GHp.Reachable v y := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by simp [ht] at h1
        exact hnot_uv_He ((hxu.mono hGHp_le_GHe).symm.trans (hxy_He.trans (hvy.mono hGHp_le_GHe).symm))
      · have hxv : GHp.Reachable x v := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by simp [ht] at h2
        have huy : GHp.Reachable u y := SimpleGraph.edist_ne_top_iff_reachable.mp fun ht => by simp [ht] at h2
        exact hnot_uv_He ((huy.mono hGHp_le_GHe).trans (hxy_He.symm.trans (hxv.mono hGHp_le_GHe)))
  have hsub_zero : ∑ k ∈ P.Ω.filter (fun k => pairDist G0 k = ⊤),
        P.π k * evalExt w (polyThroughMinParDel GH G0 u v k)
      = ∑ k ∈ (P.Ω.filter (fun k => pairDist G0 k = ⊤)).filter (fun k => pairDist GHe k = ⊤),
        P.π k * evalExt w (polyThroughMinParDel GH G0 u v k) := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot =>
      hzero_conn k hk (fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩))
  rw [hsub_zero]
  refine le_trans (Finset.sum_le_sum fun k hk => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1,
        (Finset.mem_filter.mp hk).2⟩)
      fun k hk _ => mul_nonneg (P.π_nonneg (Finset.mem_filter.mp hk).1)
        (by cases pairDist GH k with | top => exact le_rfl | coe n => exact hw_nn n))
  have hkΩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
  have hd := hpar_ge_GH k
  have hw_le : evalExt w (polyThroughMinParDel GH G0 u v k) ≤ evalExt w (pairDist GH k) := by
    cases h1 : polyThroughMinParDel GH G0 u v k with
    | top => simp only [evalExt_top]; cases pairDist GH k with | top => exact le_rfl | coe n => exact hw_nn n
    | coe n =>
      rw [h1] at hd
      cases h2 : pairDist GH k with
      | top => rw [h2] at hd; exact (ENat.natCast_ne_top n (top_unique hd)).elim
      | coe m => rw [h2] at hd; exact hw_anti (ENat.natCast_le_natCast.mp hd)
  exact mul_le_mul_of_nonneg_left hw_le (P.π_nonneg hkΩ)

/-- Fixed-radius monotone step profile `w_{r_0}(h) = 1{h ≤ r_0}` (`w_{r_0}(∞) = 0`). -/
noncomputable def stepProfile (r0 : ℕ) (r : ℝ) : ℝ :=
  if r ≤ (r0 : ℝ) then 1 else 0

/-- **Theorem 4c(2) (Fixed-Radius Step-Profile Universal Bound)**:
For EVERY integer radius `r0 ∈ {1, ..., n - 1}` (including `r0 = n - 1` for pure connectivity):
1. `P.aggResponse G (stepProfile r0) = 1 - P.tail G (r0 : ℝ)`.
2. `P.deficit GH G (stepProfile r0) = P.tailDeficit GH G (r0 : ℝ) ≤ P.univDeficit GH G`.
3. Consequently, any graph `G` achieving universal tolerance `D_∞(G) ≤ ε` satisfies
   `D_{w_{r_0}}(G) ≤ ε` simultaneously for EVERY `r0 ∈ {1, ..., n - 1}`! -/
theorem fixed_radius_step_profile_univ_bound
    [Fintype V] (P : DemandPrior V) (GH G : SimpleGraph V) (r0 : ℕ) :
    P.aggResponse G (stepProfile r0) = 1 - P.tail G (r0 : ℝ) ∧
    P.deficit GH G (stepProfile r0) = P.tailDeficit GH G (r0 : ℝ) ∧
    P.deficit GH G (stepProfile r0) ≤ P.univDeficit GH G ∧
    (∀ ε : ℝ, P.univDeficit GH G ≤ ε → P.deficit GH G (stepProfile r0) ≤ ε) := by
  have hagg : ∀ H : SimpleGraph V, P.aggResponse H (stepProfile r0) = 1 - P.tail H (r0 : ℝ) := by
    intro H
    have hsum : P.aggResponse H (stepProfile r0) + P.tail H (r0 : ℝ) = 1 := by
      unfold aggResponse tail
      rw [← Finset.sum_add_distrib, ← P.hπ_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      cases pairDist H k with
      | top => simp [evalExt_top, ltENat_top]
      | coe n =>
        simp only [evalExt_nat, stepProfile, ltENat_nat]
        by_cases hle : (n : ℝ) ≤ (r0 : ℝ)
        · have hnot : ¬ ((r0 : ℝ) < (n : ℝ)) := not_lt.mpr hle
          simp [hle, hnot]
        · have hlt : (r0 : ℝ) < (n : ℝ) := lt_of_not_ge hle
          simp [hle, hlt]
    linarith
  have hdef : P.deficit GH G (stepProfile r0) = P.tailDeficit GH G (r0 : ℝ) := by
    unfold deficit tailDeficit
    rw [hagg GH, hagg G]; ring
  have hle_univ : P.deficit GH G (stepProfile r0) ≤ P.univDeficit GH G := by
    rw [hdef]; unfold univDeficit
    exact le_csSup P.tail_diff_bddAbove ⟨(r0 : ℝ), rfl⟩
  exact ⟨hagg G, hdef, hle_univ, fun _ hε => le_trans hle_univ hε⟩

end Block6_SharpSandwichAndUniv

end DemandPrior

end SelfHealing
