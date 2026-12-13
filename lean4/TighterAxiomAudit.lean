import SelfHealingSpeedLimits.TighterBounds

/-!
# Axiom Audit for SelfHealingSpeedLimits.TighterBounds

Verifies that every formalized theorem across all 6 cleared pure-graph tighter-bound blocks
(and all 3 concrete strict-separation theorems) depends solely on Lean 4's standard logical
axioms (`propext`, `Classical.choice`, `Quot.sound`) with ZERO `sorryAx` and ZERO custom axioms.
-/

-- Block 1: Path-LP Pillar A (Budget & Cost Distance Floors + Serial Separation)
#print axioms SelfHealing.DemandPrior.budDistFloor_le_edist
#print axioms SelfHealing.DemandPrior.costDistFloor_le_edist
#print axioms SelfHealing.DemandPrior.aggResponse_le_budUpper
#print axioms SelfHealing.DemandPrior.aggResponse_le_costUpper
#print axioms SelfHealing.DemandPrior.tail_budLower_le
#print axioms SelfHealing.DemandPrior.univDeficit_budLower_le
#print axioms SelfHealing.DemandPrior.separation1_serial_P4

-- Block 2: Path-LP Pillars B & C (Fractional r-Cut, Cost-Split Knapsack, Master Duals + 2-Corridor Separation)
#print axioms SelfHealing.DemandPrior.fractional_rcut_ineq
#print axioms SelfHealing.DemandPrior.cost_split_cell_knapsack_bound
#print axioms SelfHealing.DemandPrior.master_dual_speed_limit_subset
#print axioms SelfHealing.DemandPrior.master_dual_speed_limit_schedule
#print axioms SelfHealing.DemandPrior.budget_gated_dual_cert
#print axioms SelfHealing.DemandPrior.universal_dual_speed_limit
#print axioms SelfHealing.DemandPrior.master_dual_recovers_knapsack
#print axioms SelfHealing.DemandPrior.separation2_two_corridor

-- Block 3: Combinatorial Direction A (Disjoint-Role Two-Phase Budgets, Hetero Dual + Twin-Star Separation)
#print axioms SelfHealing.DemandPrior.two_phase_disj_role_sound_and_dom
#print axioms SelfHealing.DemandPrior.two_phase_hetero_dual_cert_and_dom
#print axioms SelfHealing.DemandPrior.separation3_twin_star

-- Block 4: Combinatorial Direction B (General Initial-Component Merge Convexity)
#print axioms SelfHealing.DemandPrior.general_merge_convexity_prod

-- Block 5: Combinatorial Direction C (Contraction-Forest Invariant & Reconnection-Gated Shortcuts)
#print axioms SelfHealing.DemandPrior.contraction_forest_invariant
#print axioms SelfHealing.DemandPrior.reconnection_gated_shortcut

-- Block 6: Combinatorial Direction D (Component-Diameter Cap, Sharp Shortcut, Parallel-Deleted Bipartite Rec, Fixed-Radius Universal)
#print axioms SelfHealing.DemandPrior.component_diameter_dist_cap
#print axioms SelfHealing.DemandPrior.sharp_sh_ceiling_sound_and_dom
#print axioms SelfHealing.DemandPrior.forbidden_parallel_class_and_bip_rec
#print axioms SelfHealing.DemandPrior.fixed_radius_step_profile_univ_bound
