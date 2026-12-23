/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.EntropyAI
import Mathlib.Probability.Distributions.Uniform

/-!
# A four-task AI efficiency example

Four predictors are compared on four equally likely tasks: a constant baseline,
a small model with predictions `[0,1,1,1]`, the perfect predictor, and an
always-wrong label flip. Lean verifies their exact accuracies, the
accuracy-per-cost ordering, and that the always-wrong flip has full mutual
information. The companion NumPy script cross-checks the numerical efficiencies.
-/

noncomputable section

set_option linter.style.openClassical false

open scoped Classical ENNReal

namespace EntropyAIExample

open EntropyAI

/-- Four equally likely task instances. -/
def uniformFour : PMF (Fin 4) := PMF.uniformOfFintype (Fin 4)

lemma prob_uniformFour (i : Fin 4) : prob uniformFour i = 1 / 4 := by
  rw [prob, uniformFour, PMF.uniformOfFintype_apply]
  norm_num [ENNReal.toReal_inv]

/-- Two tasks have target 0 and two have target 1. -/
def target : Fin 4 → Fin 2 := fun i => if i.val < 2 then 0 else 1

/-- A constant baseline. -/
def baseline : Fin 4 → Fin 2 := fun _ => 0

/-- A small model with predictions `[0, 1, 1, 1]`. -/
def smallModel : Fin 4 → Fin 2 := fun i => if i.val = 0 then 0 else 1

/-- An injective label flip: always wrong, but informationally equivalent. -/
def flip : Fin 2 → Fin 2 := fun b => if b = 0 then 1 else 0

lemma flip_injective : Function.Injective flip := by decide

def alwaysWrong : Fin 4 → Fin 2 := flip ∘ target

/-- Normalized toy score units, not physical joules or hardware measurements. -/
def baselineCost : ComputeCost := ⟨1, 0, 0⟩
def smallCost : ComputeCost := ⟨3, 1, 0⟩
def largeCost : ComputeCost := ⟨15, 3, 2⟩

example : prob uniformFour 0 = 1 / 4 := prob_uniformFour 0

example : accuracy uniformFour target baseline = 1 / 2 := by
  norm_num [accuracy, target, baseline, Fin.sum_univ_four, prob_uniformFour]

example : accuracy uniformFour target smallModel = 3 / 4 := by
  norm_num [accuracy, target, smallModel, Fin.sum_univ_four, prob_uniformFour]

example : accuracy uniformFour target target = 1 :=
  accuracy_perfect uniformFour target

example : accuracy uniformFour target alwaysWrong = 0 := by
  norm_num [accuracy, alwaysWrong, target, flip, Function.comp_apply,
    Fin.sum_univ_four, prob_uniformFour]

example : mutualInformation uniformFour target baseline = 0 := by
  unfold baseline
  exact mutualInformation_const uniformFour target (0 : Fin 2)

example : mutualInformation uniformFour target target = expectedSurprisal uniformFour target :=
  mutualInformation_perfect uniformFour target

/-- Full mutual information does not imply correctness. -/
example : mutualInformation uniformFour target alwaysWrong =
    expectedSurprisal uniformFour target := by
  simpa [alwaysWrong] using
    mutualInformation_comp_injective uniformFour target flip flip_injective

example : totalCost baselineCost = 1 := by
  norm_num [totalCost, baselineCost]

example : totalCost smallCost = 4 := by
  norm_num [totalCost, smallCost]

example : totalCost largeCost = 20 := by
  norm_num [totalCost, largeCost]

/-- The constant baseline has better accuracy/cost than the small model here. -/
example : accuracyEfficiency uniformFour target smallModel smallCost <
    accuracyEfficiency uniformFour target baseline baselineCost := by
  have hsmall : accuracy uniformFour target smallModel = 3 / 4 := by
    norm_num [accuracy, target, smallModel, Fin.sum_univ_four, prob_uniformFour]
  have hbaseline : accuracy uniformFour target baseline = 1 / 2 := by
    norm_num [accuracy, target, baseline, Fin.sum_univ_four, prob_uniformFour]
  rw [accuracyEfficiency, accuracyEfficiency, hsmall, hbaseline]
  norm_num [efficiency, totalCost, smallCost, baselineCost]

/-- The perfect model is less accuracy-efficient than the small model in this toy example. -/
example : accuracyEfficiency uniformFour target target largeCost <
    accuracyEfficiency uniformFour target smallModel smallCost := by
  have hsmall : accuracy uniformFour target smallModel = 3 / 4 := by
    norm_num [accuracy, target, smallModel, Fin.sum_univ_four, prob_uniformFour]
  rw [accuracyEfficiency, accuracyEfficiency, accuracy_perfect, hsmall]
  norm_num [efficiency, totalCost, largeCost, smallCost]

end EntropyAIExample
