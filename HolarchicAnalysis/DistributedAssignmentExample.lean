/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.DistributedAssignment
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Uniform

/-!
# A two-task distributed-assignment example

Two equally likely tasks have distinct targets. Local observation is constant,
while global observation reveals the target, so augmentation gains exactly `log 2`
nats. Utility is held at zero to isolate execution savings and overhead. Cheap
overhead gives positive net benefit; expensive overhead gives negative net benefit
and satisfies the conditional `β = κ = 2` information-cost hypotheses.

All costs are normalized toy units, not hardware measurements. Every check is an
exact Lean proof; the companion NumPy script is a numerical consistency check only.
-/

noncomputable section

set_option linter.style.openClassical false

open scoped Classical ENNReal

namespace DistributedAssignmentExample

open EntropyAI DistributedAssignment

/-! ## Tasks and observations -/

/-- Two equally likely task instances. -/
def uniformTwo : PMF (Fin 2) := PMF.uniformOfFintype (Fin 2)

lemma prob_uniformTwo (i : Fin 2) : prob uniformTwo i = 1 / 2 := by
  rw [prob, uniformTwo, PMF.uniformOfFintype_apply]
  norm_num [ENNReal.toReal_inv]

/-- Each task requires its own index as target. -/
def target : Fin 2 → Fin 2 := id

/-- Local observation reveals nothing about the target. -/
def localObservation : Fin 2 → Fin 2 := fun _ => 0

/-- Additional global observation reveals the target. -/
def globalObservation : Fin 2 → Fin 2 := id

/-- The local decoder ignores its input. -/
def localDecode : Fin 2 → Fin 2 := fun _ => 0

/-- The global decoder reads the additional global observation. -/
def globalDecode : Fin 2 × Fin 2 → Fin 2 := Prod.snd

lemma outputProb_target (i : Fin 2) : outputProb uniformTwo target i = 1 / 2 := by
  fin_cases i <;> norm_num [outputProb, target, prob_uniformTwo, Fin.sum_univ_two]

/-- The target has entropy `log 2` nats. -/
lemma expectedSurprisal_target :
    expectedSurprisal uniformTwo target = Real.log 2 := by
  unfold expectedSurprisal surprisal
  have hfiber (i : Fin 2) : outputProb uniformTwo target (target i) = 1 / 2 := by
    rw [outputProb_target]
  simp_rw [hfiber, prob_uniformTwo]
  rw [Fin.sum_univ_two]
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hlog]
  ring

lemma mutualInformation_localObservation_eq_zero :
    mutualInformation uniformTwo target localObservation = 0 := by
  unfold localObservation
  exact mutualInformation_const uniformTwo target 0

/-- The constant local assignment also has zero target information. -/
lemma mutualInformation_localAssignment_eq_zero :
    mutualInformation uniformTwo target
      (localAssignment localObservation localDecode) = 0 := by
  have heq : localAssignment localObservation localDecode = (fun _ => 0) := by
    funext i
    rfl
  rw [heq]
  exact mutualInformation_const uniformTwo target 0

/-- Embed a target as `(0, target)` in the augmented observation space. -/
def embedTarget : Fin 2 → Fin 2 × Fin 2 := fun t => (0, t)

lemma embedTarget_injective : Function.Injective embedTarget := by
  intro a b h
  simpa [embedTarget] using congrArg Prod.snd h

/-- Augmented observation has exactly the target's mutual information. -/
lemma mutualInformation_augmentedObservation_eq_log_two :
    mutualInformation uniformTwo target
      (augmentedObservation localObservation globalObservation) = Real.log 2 := by
  have h := mutualInformation_comp_injective uniformTwo target embedTarget embedTarget_injective
  rw [expectedSurprisal_target] at h
  have heq : embedTarget ∘ target =
      augmentedObservation localObservation globalObservation := by
    funext i
    rfl
  rw [← heq]
  exact h

/-- The information gained from global observation is exactly `log 2` nats. -/
lemma augmentedInformationGain_eq_log_two :
    augmentedInformationGain uniformTwo target localObservation globalObservation =
      Real.log 2 := by
  rw [augmentedInformationGain, mutualInformation_augmentedObservation_eq_log_two,
    mutualInformation_localObservation_eq_zero, sub_zero]

/-- The global decoder recovers the target exactly. -/
lemma globalAssignment_eq_target :
    globalAssignment localObservation globalObservation globalDecode = target := by
  funext i
  rfl

/-- The decoded global assignment captures all `log 2` nats of target information. -/
lemma mutualInformation_globalAssignment_eq_log_two :
    mutualInformation uniformTwo target
      (globalAssignment localObservation globalObservation globalDecode) = Real.log 2 := by
  rw [globalAssignment_eq_target, mutualInformation_perfect, expectedSurprisal_target]

/-! ## Normalized strategy costs -/

/-- Zero utility isolates execution and overhead effects. -/
def zeroUtility : Fin 2 → ℝ := fun _ => 0

/-- Local execution costs 2 per task and has no assignment overhead. -/
def baselineStrategy : AssignmentStrategy (Fin 2) (Fin 2) where
  assignment := localAssignment localObservation localDecode
  utility := zeroUtility
  executionCost := fun _ => 2
  overhead := ⟨0, 0, 0⟩

/-- Global execution costs 1 per task; assignment plus communication overhead is 2. -/
def expensiveStrategy : AssignmentStrategy (Fin 2) (Fin 2) where
  assignment := globalAssignment localObservation globalObservation globalDecode
  utility := zeroUtility
  executionCost := fun _ => 1
  overhead := ⟨1, 1, 0⟩

/-- The same global execution with total overhead `1 / 2`. -/
def cheapStrategy : AssignmentStrategy (Fin 2) (Fin 2) where
  assignment := globalAssignment localObservation globalObservation globalDecode
  utility := zeroUtility
  executionCost := fun _ => 1
  overhead := ⟨1 / 2, 0, 0⟩

lemma expectedExecutionCost_baseline :
    expectedExecutionCost uniformTwo baselineStrategy = 2 := by
  norm_num [expectedExecutionCost, expectedUtility, baselineStrategy,
    prob_uniformTwo, Fin.sum_univ_two]

lemma expectedExecutionCost_expensive :
    expectedExecutionCost uniformTwo expensiveStrategy = 1 := by
  norm_num [expectedExecutionCost, expectedUtility, expensiveStrategy,
    prob_uniformTwo, Fin.sum_univ_two]

lemma expectedExecutionCost_cheap :
    expectedExecutionCost uniformTwo cheapStrategy = 1 := by
  norm_num [expectedExecutionCost, expectedUtility, cheapStrategy,
    prob_uniformTwo, Fin.sum_univ_two]

lemma utilityGain_baseline_expensive :
    utilityGain uniformTwo baselineStrategy expensiveStrategy = 0 := by
  norm_num [utilityGain, expectedAssignmentUtility, expectedUtility, baselineStrategy,
    expensiveStrategy, zeroUtility, prob_uniformTwo, Fin.sum_univ_two]

lemma utilityGain_baseline_cheap :
    utilityGain uniformTwo baselineStrategy cheapStrategy = 0 := by
  norm_num [utilityGain, expectedAssignmentUtility, expectedUtility, baselineStrategy,
    cheapStrategy, zeroUtility, prob_uniformTwo, Fin.sum_univ_two]

lemma executionSavings_baseline_expensive :
    executionSavings uniformTwo baselineStrategy expensiveStrategy = 1 := by
  rw [executionSavings, expectedExecutionCost_baseline, expectedExecutionCost_expensive]
  norm_num

lemma executionSavings_baseline_cheap :
    executionSavings uniformTwo baselineStrategy cheapStrategy = 1 := by
  rw [executionSavings, expectedExecutionCost_baseline, expectedExecutionCost_cheap]
  norm_num

lemma overheadIncrement_baseline_expensive :
    overheadIncrement baselineStrategy expensiveStrategy = 2 := by
  norm_num [overheadIncrement, baselineStrategy, expensiveStrategy, totalOverhead]

lemma overheadIncrement_baseline_cheap :
    overheadIncrement baselineStrategy cheapStrategy = 1 / 2 := by
  norm_num [overheadIncrement, baselineStrategy, cheapStrategy, totalOverhead]

/-- Baseline expected net value is `-2`. -/
lemma netValue_baseline : netValue uniformTwo baselineStrategy = -2 := by
  norm_num [netValue, expectedAssignmentUtility, expectedExecutionCost,
    expectedUtility, baselineStrategy,
    zeroUtility, totalOverhead, prob_uniformTwo, Fin.sum_univ_two]

/-- Expensive global expected net value is `-3`. -/
lemma netValue_expensive : netValue uniformTwo expensiveStrategy = -3 := by
  norm_num [netValue, expectedAssignmentUtility, expectedExecutionCost,
    expectedUtility, expensiveStrategy,
    zeroUtility, totalOverhead, prob_uniformTwo, Fin.sum_univ_two]

/-- Cheap global expected net value is `-3 / 2`. -/
lemma netValue_cheap : netValue uniformTwo cheapStrategy = -3 / 2 := by
  norm_num [netValue, expectedAssignmentUtility, expectedExecutionCost,
    expectedUtility, cheapStrategy,
    zeroUtility, totalOverhead, prob_uniformTwo, Fin.sum_univ_two]

/-- Expensive global assignment loses one normalized unit overall. -/
lemma netBenefit_baseline_expensive :
    netBenefit uniformTwo baselineStrategy expensiveStrategy = -1 := by
  rw [netBenefit_eq, utilityGain_baseline_expensive, executionSavings_baseline_expensive,
    overheadIncrement_baseline_expensive]
  norm_num

/-- Cheap global assignment gains one half normalized unit overall. -/
lemma netBenefit_baseline_cheap :
    netBenefit uniformTwo baselineStrategy cheapStrategy = 1 / 2 := by
  rw [netBenefit_eq, utilityGain_baseline_cheap, executionSavings_baseline_cheap,
    overheadIncrement_baseline_cheap]
  norm_num

lemma positive_netBenefit_baseline_cheap :
    0 < netBenefit uniformTwo baselineStrategy cheapStrategy := by
  rw [netBenefit_baseline_cheap]
  norm_num

lemma nonpositive_netBenefit_baseline_expensive :
    netBenefit uniformTwo baselineStrategy expensiveStrategy ≤ 0 := by
  rw [netBenefit_baseline_expensive]
  norm_num

/-! ## Non-vacuous conditional threshold instance -/

lemma executionSavings_le_two_mul_informationGain :
    executionSavings uniformTwo baselineStrategy expensiveStrategy ≤
      2 * augmentedInformationGain uniformTwo target localObservation globalObservation := by
  rw [executionSavings_baseline_expensive, augmentedInformationGain_eq_log_two]
  nlinarith [Real.log_two_gt_d9]

lemma two_mul_informationGain_le_overheadIncrement :
    2 * augmentedInformationGain uniformTwo target localObservation globalObservation ≤
      overheadIncrement baselineStrategy expensiveStrategy := by
  rw [augmentedInformationGain_eq_log_two, overheadIncrement_baseline_expensive]
  nlinarith [Real.log_two_lt_d9]

/-- The general conditional theorem applies with `β = κ = 2`; its hypotheses are
therefore satisfiable rather than vacuous in this example. -/
lemma netBenefit_expensive_of_information_cost_dominates :
    netBenefit uniformTwo baselineStrategy expensiveStrategy ≤ 0 :=
  netBenefit_nonpos_of_information_cost_dominates uniformTwo target
    localObservation globalObservation baselineStrategy expensiveStrategy 2 2
    (by rw [utilityGain_baseline_expensive]) le_rfl
    executionSavings_le_two_mul_informationGain two_mul_informationGain_le_overheadIncrement

end DistributedAssignmentExample
