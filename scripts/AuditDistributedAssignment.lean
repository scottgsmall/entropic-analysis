/-
Target-specific axiom audit for the distributed-assignment modules.
Run with: lake env lean scripts/AuditDistributedAssignment.lean

Every report should contain only standard logical axioms (`propext`,
`Classical.choice`, and `Quot.sound`). In particular, no report should contain
`sorryAx` or either opt-in open axiom from `HolarchicAnalysis.OpenProblems`.
The 42 prints cover every named lemma in the two new modules.
-/

import HolarchicAnalysis.DistributedAssignmentExample

open DistributedAssignment DistributedAssignmentExample

#print axioms mutualInformation_localAssignment_le
#print axioms mutualInformation_localObservation_le_augmented
#print axioms expectedSurprisal_localObservation_le_augmented
#print axioms mutualInformation_localAssignment_le_augmented
#print axioms mutualInformation_globalAssignment_le_augmented
#print axioms augmentedInformationGain_nonneg
#print axioms expectedExtropy_localAssignment_le
#print axioms totalOverhead_nonneg
#print axioms expectedExecutionCost_nonneg
#print axioms netBenefit_eq
#print axioms positive_netBenefit_iff
#print axioms netBenefit_le_of_information_cost_bounds
#print axioms netBenefit_nonpos_of_information_cost_dominates
#print axioms prob_uniformTwo
#print axioms outputProb_target
#print axioms expectedSurprisal_target
#print axioms mutualInformation_localObservation_eq_zero
#print axioms mutualInformation_localAssignment_eq_zero
#print axioms embedTarget_injective
#print axioms mutualInformation_augmentedObservation_eq_log_two
#print axioms augmentedInformationGain_eq_log_two
#print axioms globalAssignment_eq_target
#print axioms mutualInformation_globalAssignment_eq_log_two
#print axioms expectedExecutionCost_baseline
#print axioms expectedExecutionCost_expensive
#print axioms expectedExecutionCost_cheap
#print axioms utilityGain_baseline_expensive
#print axioms utilityGain_baseline_cheap
#print axioms executionSavings_baseline_expensive
#print axioms executionSavings_baseline_cheap
#print axioms overheadIncrement_baseline_expensive
#print axioms overheadIncrement_baseline_cheap
#print axioms netValue_baseline
#print axioms netValue_expensive
#print axioms netValue_cheap
#print axioms netBenefit_baseline_expensive
#print axioms netBenefit_baseline_cheap
#print axioms positive_netBenefit_baseline_cheap
#print axioms nonpositive_netBenefit_baseline_expensive
#print axioms executionSavings_le_two_mul_informationGain
#print axioms two_mul_informationGain_le_overheadIncrement
#print axioms netBenefit_expensive_of_information_cost_dominates
