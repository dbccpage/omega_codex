import Init
import OmegaEngine.Moscow.Operads.Colours
import OmegaEngine.Moscow.Operads.Planar
import OmegaEngine.Moscow.Operads.Subcolours
import OmegaEngine.Moscow.Operads.Polarized
import OmegaEngine.Moscow.Operads.WolandSwarm

/-!
# Complete Axiom Census (`#print axioms`) Across `OmegaEngine.Moscow.Operads.*`

AuthorityEffect: None.
GenesisEffect: None.
authorized_by: None.

Verifies that every exported theorem across `Colours`, `Planar`, `Subcolours`,
`Polarized`, and `WolandSwarm` depends exclusively on Lean core axioms
(`propext`, `Quot.sound` at most) with ZERO `sorryAx`, ZERO custom axioms,
and ZERO `Classical.choice`.
-/

namespace OmegaEngine.Moscow.Operads.AxiomAudit

-- Colours.lean
#print axioms OmegaEngine.Moscow.Operads.allColours_length
#print axioms OmegaEngine.Moscow.Operads.allColours_nodup
#print axioms OmegaEngine.Moscow.Operads.colour_mem_allColours
#print axioms OmegaEngine.Moscow.Operads.colour_string_roundtrip
#print axioms OmegaEngine.Moscow.Operads.colour_fromString_rejects_open
#print axioms OmegaEngine.Moscow.Operads.allSwarmWings_length
#print axioms OmegaEngine.Moscow.Operads.swarmWing_mem_all
#print axioms OmegaEngine.Moscow.Operads.allDdcOps_length
#print axioms OmegaEngine.Moscow.Operads.allDdcOps_nodup
#print axioms OmegaEngine.Moscow.Operads.ddcOp_mem_all
#print axioms OmegaEngine.Moscow.Operads.ddcOp_letter_roundtrip
#print axioms OmegaEngine.Moscow.Operads.ddcOp_rejects_cp
#print axioms OmegaEngine.Moscow.Operads.estateHostSeatList_length
#print axioms OmegaEngine.Moscow.Operads.terms_combine_assoc
#print axioms OmegaEngine.Moscow.Operads.mkReceipt_on_terms
#print axioms OmegaEngine.Moscow.Operads.receipt_non_authority

-- Planar.lean
#print axioms OmegaEngine.Moscow.Operads.opWellFormedBool_iff
#print axioms OmegaEngine.Moscow.Operads.identityOp_arity
#print axioms OmegaEngine.Moscow.Operads.identityOp_output
#print axioms OmegaEngine.Moscow.Operads.identityOp_wellFormed
#print axioms OmegaEngine.Moscow.Operads.identity_not_spoofed_by_name
#print axioms OmegaEngine.Moscow.Operads.wellTypedBool_iff
#print axioms OmegaEngine.Moscow.Operads.identityTree_wellTyped
#print axioms OmegaEngine.Moscow.Operads.graftAt_leaf_left
#print axioms OmegaEngine.Moscow.Operads.graftAt_leaf_right
#print axioms OmegaEngine.Moscow.Operads.graftAt_output
#print axioms OmegaEngine.Moscow.Operads.graftAt_wellTyped
#print axioms OmegaEngine.Moscow.Operads.graftAt_leaves
#print axioms OmegaEngine.Moscow.Operads.graftAt_leaves_length
#print axioms OmegaEngine.Moscow.Operads.graftAt_some_of_valid
#print axioms OmegaEngine.Moscow.Operads.graftAt_wellTyped_and_boundary
#print axioms OmegaEngine.Moscow.Operads.graftAt_none_of_oob
#print axioms OmegaEngine.Moscow.Operads.graftAt_none_of_mismatch
#print axioms OmegaEngine.Moscow.Operads.graftAt_seq_assoc_bind
#print axioms OmegaEngine.Moscow.Operads.graftAt_seq_assoc
#print axioms OmegaEngine.Moscow.Operads.graftAt_par_assoc
#print axioms OmegaEngine.Moscow.Operads.normalize_left_unit
#print axioms OmegaEngine.Moscow.Operads.normalize_graftAt_left_unit
#print axioms OmegaEngine.Moscow.Operads.normalize_graftAt_right_unit
#print axioms OmegaEngine.Moscow.Operads.normalize_preserves_wellTyped
#print axioms OmegaEngine.Moscow.Operads.normalize_idempotent
#print axioms OmegaEngine.Moscow.Operads.composeAt_ok_sound
#print axioms OmegaEngine.Moscow.Operads.mem_treeOps_graftAt
#print axioms OmegaEngine.Moscow.Operads.antiOp_subject_preservation
#print axioms OmegaEngine.Moscow.Operads.antiOp_findings_monotone
#print axioms OmegaEngine.Moscow.Operads.screenTree_fail_closed
#print axioms OmegaEngine.Moscow.Operads.graftAt_refusal_monotone_inner
#print axioms OmegaEngine.Moscow.Operads.graftAt_refusal_monotone_outer
#print axioms OmegaEngine.Moscow.Operads.graftAt_preserves_slice
#print axioms OmegaEngine.Moscow.Operads.graftAt_preserves_wings
#print axioms OmegaEngine.Moscow.Operads.ExactRat.add_nonpos
#print axioms OmegaEngine.Moscow.Operads.somaticDecay_le_self
#print axioms OmegaEngine.Moscow.Operads.treeDeltaPhi_graftAt
#print axioms OmegaEngine.Moscow.Operads.graftAt_preserves_contractive
#print axioms OmegaEngine.Moscow.Operads.treeDeltaPhi_nonpos_of_ops
#print axioms OmegaEngine.Moscow.Operads.treg_downgrades_above_threshold
#print axioms OmegaEngine.Moscow.Operads.treg_sample_floor_guard
#print axioms OmegaEngine.Moscow.Operads.treg_exact_boundary_no_downgrade
#print axioms OmegaEngine.Moscow.Operads.treg_protected_gate_immune
#print axioms OmegaEngine.Moscow.Operads.treg_boundary_witnesses
#print axioms OmegaEngine.Moscow.Operads.emitOpReceipt_non_authority
#print axioms OmegaEngine.Moscow.Operads.emitTreeReceipt_non_authority
#print axioms OmegaEngine.Moscow.Operads.grafted_tree_receipt_non_authority
#print axioms OmegaEngine.Moscow.Operads.emitTregReceipt_non_authority

-- Subcolours.lean (specifically verifying ZERO Classical.choice on par_assoc!)
#print axioms OmegaEngine.Moscow.Operads.Subcolours.allSubColours_length
#print axioms OmegaEngine.Moscow.Operads.Subcolours.subColour_mem_all
#print axioms OmegaEngine.Moscow.Operads.Subcolours.refines_iff_erase
#print axioms OmegaEngine.Moscow.Operads.Subcolours.erase_collapses_swap
#print axioms OmegaEngine.Moscow.Operads.Subcolours.swap_is_distinct
#print axioms OmegaEngine.Moscow.Operads.Subcolours.port_swap_is_distinct
#print axioms OmegaEngine.Moscow.Operads.Subcolours.graftAt_output
#print axioms OmegaEngine.Moscow.Operads.Subcolours.graftAt_leaves
#print axioms OmegaEngine.Moscow.Operads.Subcolours.graftAt_leaves_length
#print axioms OmegaEngine.Moscow.Operads.Subcolours.subGraftAt_seq_assoc
#print axioms OmegaEngine.Moscow.Operads.Subcolours.graftAt_par_assoc
#print axioms OmegaEngine.Moscow.Operads.Subcolours.graftChildren_par_assoc
#print axioms OmegaEngine.Moscow.Operads.Subcolours.subGraftAt_par_assoc
#print axioms OmegaEngine.Moscow.Operads.Subcolours.eraseTree_output
#print axioms OmegaEngine.Moscow.Operads.Subcolours.eraseTree_leaves
#print axioms OmegaEngine.Moscow.Operads.Subcolours.eraseTree_preserves_wellTyped
#print axioms OmegaEngine.Moscow.Operads.Subcolours.eraseTree_preserves_graftAt
#print axioms OmegaEngine.Moscow.Operads.Subcolours.eraseTree_preserves_seq_assoc
#print axioms OmegaEngine.Moscow.Operads.Subcolours.eraseTree_preserves_par_assoc
#print axioms OmegaEngine.Moscow.Operads.Subcolours.allFacetAxes_length
#print axioms OmegaEngine.Moscow.Operads.Subcolours.allFacetAxes_nodup
#print axioms OmegaEngine.Moscow.Operads.Subcolours.executable_requires_held_terms

-- Polarized.lean (`OP-19` 4-polarity core)
#print axioms OmegaEngine.Moscow.Operads.Polarized.allPolarity4_length
#print axioms OmegaEngine.Moscow.Operads.Polarized.allPolarity4_nodup
#print axioms OmegaEngine.Moscow.Operads.Polarized.polarity4_mem_all
#print axioms OmegaEngine.Moscow.Operads.Polarized.toBinary_constructive
#print axioms OmegaEngine.Moscow.Operads.Polarized.toBinary_interrogative
#print axioms OmegaEngine.Moscow.Operads.Polarized.toBinary_corrective
#print axioms OmegaEngine.Moscow.Operads.Polarized.toBinary_gate
#print axioms OmegaEngine.Moscow.Operads.Polarized.polarity4_detection_repair_orthogonal
#print axioms OmegaEngine.Moscow.Operads.Polarized.graftGuard_rejects_global_slot
#print axioms OmegaEngine.Moscow.Operads.Polarized.graftGuard_rejects_non_interrogative
#print axioms OmegaEngine.Moscow.Operads.Polarized.dualControlPassedBool_iff
#print axioms OmegaEngine.Moscow.Operads.Polarized.interrogative_preserves_subject
#print axioms OmegaEngine.Moscow.Operads.Polarized.findingMonotonicity_interrogative_append
#print axioms OmegaEngine.Moscow.Operads.Polarized.corrective_preserves_subject_and_findings
#print axioms OmegaEngine.Moscow.Operads.Polarized.findingMonotonicity_historical_across_repair
#print axioms OmegaEngine.Moscow.Operads.Polarized.findingMonotonicity_active_without_resolution
#print axioms OmegaEngine.Moscow.Operads.Polarized.repairStep_refused_retains_all_active
#print axioms OmegaEngine.Moscow.Operads.Polarized.gate4_non_authority
#print axioms OmegaEngine.Moscow.Operads.Polarized.gate4_refuses_when_findings_nonempty

-- WolandSwarm.lean
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.allPortNames_length
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.allRoutingTerminals_length
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.budgetCeiling_withinBool_iff
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.narrowsBool_iff
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.narrows_refl
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.narrows_trans
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.graftAt_preserves_ports
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.graftAt_preserves_specialization
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.narrowing_preserves_tree_specialization
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.selectOperandsChecked_sound
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.selectOperandsChecked_refuses_unpromoted_head
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.twoSignalScreen_both_quarantines
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.twoSignalScreen_signal2_alone_collapses
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.twoSignalScreen_non_independent_collapses
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.twoSignalScreen_clean_allows_diagnostic
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.twoSignalScreen_non_authority
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.workflowQuotient_idempotent_collapse
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.workflowQuotient_non_idempotent_kept
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.workflowQuotient_preserves_order
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.reduceStages_idem
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.reduceStages_preserves_portsMatch
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.gateIdeal_two_sided_left
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.gateIdeal_two_sided_right
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.gateIdeal_preserves_hasNonIdentityOp
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.identityTree_outside_gateIdeal
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.InputPerm.id_comp
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.InputPerm.comp_id
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.InputPerm.comp_assoc
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.InputPerm.inv_comp
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.InputPerm.comp_inv
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.routeInputs_lookup
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.graftPerm_inner_slot
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.graftPerm_outer_prefix
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.graftReindexed_equivariant_and_wellTyped
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.graftReindexed_seq_assoc_planar
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.graftReindexed_par_assoc_planar
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.perm201_routes_abc
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.demandStep_eq_prior_iff
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.host_effect_is_none
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.no_kernel_host
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.xrx_host_differs_from_build
#print axioms OmegaEngine.Moscow.Operads.WolandSwarm.runHost_holds_on

end OmegaEngine.Moscow.Operads.AxiomAudit
