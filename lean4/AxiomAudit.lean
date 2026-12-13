import SelfHealingSpeedLimits

/-!
# Axiom Audit for SelfHealingSpeedLimits

Verifies that every formalized theorem, proposition, and corollary across all 7 modules
depends solely on Lean 4's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`)
with ZERO `sorryAx` and ZERO custom axioms.
-/

-- Section 4: Monotone Recovery and Exact Deficit Transfer
#print axioms SelfHealing.DemandPrior.failure_restoration_monotonicity
#print axioms SelfHealing.DemandPrior.one_sub_aggResponse_eq_integral
#print axioms SelfHealing.DemandPrior.exact_dynamic_distance_tail_transfer
#print axioms SelfHealing.DemandPrior.exact_discrete_transfer
#print axioms SelfHealing.DemandPrior.single_edge_edist_update
#print axioms SelfHealing.DemandPrior.exact_single_edge_repair_gain

-- Section 5: Topology-Induced Bounds on Repair Power
#print axioms SelfHealing.DemandPrior.gain_decomposition
#print axioms SelfHealing.DemandPrior.single_edge_gain_dichotomy
#print axioms SelfHealing.DemandPrior.general_influence_mass_bound
#print axioms SelfHealing.DemandPrior.shortcut_detour_stretch_bounds
#print axioms SelfHealing.FiveNodeCounterexample.batch_strict_superadditivity_counterexample
#print axioms SelfHealing.DemandPrior.topological_speed_limit
#print axioms SelfHealing.DemandPrior.two_phase_cumulative_speed_limit
#print axioms SelfHealing.DemandPrior.heterogeneous_knapsack_bound
#print axioms SelfHealing.DemandPrior.poly_sandwich_ceilings

-- Section 6: Fundamental Recovery-Time Bounds
#print axioms SelfHealing.DemandPrior.algorithm_independent_speed_limit
#print axioms SelfHealing.DemandPrior.algorithm_independent_speed_limit_zero
#print axioms SelfHealing.DemandPrior.one_edge_per_slot_lower_bound
#print axioms SelfHealing.DemandPrior.proportional_recovery_lower_bound
#print axioms SelfHealing.DemandPrior.proportional_recovery_upper_bound

-- Section 7: Profile-Universal Recovery
#print axioms SelfHealing.DemandPrior.worst_profile_deficit_identity
#print axioms SelfHealing.DemandPrior.uniform_recovery_equivalence
#print axioms SelfHealing.DemandPrior.worst_profile_action_gain
#print axioms SelfHealing.DemandPrior.profile_universal_speed_limit

-- Section 8: Exact Speed Limits for Tree Restoration
#print axioms SelfHealing.DemandPrior.exact_tree_pair_influence
#print axioms SelfHealing.DemandPrior.tree_product_and_uniform_mass
#print axioms SelfHealing.DemandPrior.tree_optimal_count_iff
#print axioms SelfHealing.DemandPrior.tight_complete_failure_tree_speed_limit

-- Section 9: One Cycle — Exact Shortcut Geometry and Redundancy Value
#print axioms SelfHealing.DemandPrior.UnicyclicSetup.unicyclic_distance_decomposition
#print axioms SelfHealing.DemandPrior.unicycle_linear_mass_suffix
#print axioms SelfHealing.DemandPrior.exact_universal_shortcut_gain
#print axioms SelfHealing.DemandPrior.unicycle_depth_convolution_identity
#print axioms SelfHealing.DemandPrior.unicycle_bridge_cycle_dichotomy

-- Sections 10–12: Distortion, Certification Delay, Finite-Radius Certificate, Scope
#print axioms SelfHealing.FiveNodeCounterexample.distortion_not_lyapunov_counterexample
#print axioms SelfHealing.sound_certification_delay
#print axioms SelfHealing.optimal_summary_envelope
#print axioms SelfHealing.DemandPrior.exact_finite_radius_tail_certificate
#print axioms SelfHealing.DemandPrior.upper_envelope_no_lower_service
