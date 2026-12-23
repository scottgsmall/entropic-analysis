/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.EntropyAI
import Mathlib.Probability.Distributions.Uniform

/-!
# Task-weighted utility, marginal training utility, and Pareto cost dominance

`EntropyAI` keeps information (surprisal, mutual information) separate from task
utility and compute cost. This file adds the utility side:

* `expectedUtility` is the task-weighted expected value of a per-task utility
  assignment `u : Ω → ℝ` under the empirical task distribution `p`.
* `expectedUtilityEfficiency` is expected utility per unit scalar cost.
* `correctnessUtility` specializes utility to the 0/1 correctness indicator, and
  we prove `expectedUtility` of it is exactly `accuracy`.
* `marginalTrainingUtilityEfficiency` scores the *utility gain* of retraining per
  unit training cost, with an accuracy-gain specialization.
* `CostParetoDominates` and `PredictorParetoDominates` give componentwise Pareto
  dominance over the three cost counters (and over utility-cost pairs), with
  monotonicity of `totalCost` and of efficiency.

All lemmas are proved; nothing is left as `sorry`. Evidence label: exact symbolic
proofs in Lean, plus small `example` checks at the end. Hardware-level cost
claims remain external: `ComputeCost` components are logical counters whose
units must be normalized before comparison.
-/

noncomputable section

set_option linter.style.openClassical false

open scoped Classical

namespace EntropyAI

open Set MeasureTheory ENNReal

variable {Ω : Type*}

/-! ### Accuracy specialization -/

/-- Utility paying `1` exactly when the prediction matches the target. -/
def correctnessUtility {A : Type*} (target prediction : Ω → A) : Ω → ℝ :=
  fun ω => if target ω = prediction ω then 1 else 0

lemma correctnessUtility_nonneg {A : Type*} (target prediction : Ω → A) (ω : Ω) :
    0 ≤ correctnessUtility target prediction ω := by
  unfold correctnessUtility
  split_ifs <;> norm_num

lemma correctnessUtility_le_one {A : Type*} (target prediction : Ω → A) (ω : Ω) :
    correctnessUtility target prediction ω ≤ 1 := by
  unfold correctnessUtility
  split_ifs <;> norm_num

/-! ## Task-weighted expected utility -/

section Finite

variable [Fintype Ω]

/-- Expected task-weighted utility of the per-task utility assignment `u`
under the task distribution `p`. -/
def expectedUtility (p : PMF Ω) (u : Ω → ℝ) : ℝ :=
  ∑ ω, prob p ω * u ω

lemma expectedUtility_nonneg (p : PMF Ω) {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω) :
    0 ≤ expectedUtility p u := by
  unfold expectedUtility
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (prob_nonneg p ω) (hu ω)

/-- Upper bound: pointwise `u ω ≤ b` gives `expectedUtility p u ≤ b`. -/
lemma expectedUtility_le_of_forall_le (p : PMF Ω) {u : Ω → ℝ} {b : ℝ} (hu : ∀ ω, u ω ≤ b) :
    expectedUtility p u ≤ b := by
  calc
    expectedUtility p u ≤ ∑ ω, prob p ω * b := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hu ω) (prob_nonneg p ω)
    _ = (∑ ω, prob p ω) * b := by rw [Finset.sum_mul]
    _ = b := by rw [sum_prob p, one_mul]

/-- Lower bound: pointwise `b ≤ u ω` gives `b ≤ expectedUtility p u`. -/
lemma le_expectedUtility_of_forall_le (p : PMF Ω) {u : Ω → ℝ} {b : ℝ} (hu : ∀ ω, b ≤ u ω) :
    b ≤ expectedUtility p u := by
  calc
    b = (∑ ω, prob p ω) * b := by rw [sum_prob p, one_mul]
    _ = ∑ ω, prob p ω * b := by rw [Finset.sum_mul]
    _ ≤ expectedUtility p u := by
      unfold expectedUtility
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hu ω) (prob_nonneg p ω)

/-- A `[0,1]`-valued utility has expected utility in `[0,1]`. -/
lemma expectedUtility_mem_Icc (p : PMF Ω) {u : Ω → ℝ} (h0 : ∀ ω, 0 ≤ u ω) (h1 : ∀ ω, u ω ≤ 1) :
    expectedUtility p u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨expectedUtility_nonneg p h0, expectedUtility_le_of_forall_le p h1⟩

lemma expectedUtility_const (p : PMF Ω) (b : ℝ) : expectedUtility p (fun _ => b) = b := by
  rw [expectedUtility, ← Finset.sum_mul, sum_prob p, one_mul]

/-! ### Linearity -/

lemma expectedUtility_add (p : PMF Ω) (u v : Ω → ℝ) :
    expectedUtility p (fun ω => u ω + v ω) = expectedUtility p u + expectedUtility p v := by
  simp only [expectedUtility, mul_add]
  rw [Finset.sum_add_distrib]

lemma expectedUtility_sub (p : PMF Ω) (u v : Ω → ℝ) :
    expectedUtility p (fun ω => u ω - v ω) = expectedUtility p u - expectedUtility p v := by
  simp only [expectedUtility, mul_sub]
  rw [Finset.sum_sub_distrib]

lemma expectedUtility_smul (p : PMF Ω) (c : ℝ) (u : Ω → ℝ) :
    expectedUtility p (fun ω => c * u ω) = c * expectedUtility p u := by
  unfold expectedUtility
  calc
    ∑ ω, prob p ω * (c * u ω) = ∑ ω, c * (prob p ω * u ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = c * ∑ ω, prob p ω * u ω := by rw [Finset.mul_sum]

/-- Expected utility is monotone in the utility assignment. -/
lemma expectedUtility_mono (p : PMF Ω) {u v : Ω → ℝ} (h : ∀ ω, u ω ≤ v ω) :
    expectedUtility p u ≤ expectedUtility p v := by
  unfold expectedUtility
  apply Finset.sum_le_sum
  intro ω _
  exact mul_le_mul_of_nonneg_left (h ω) (prob_nonneg p ω)

/-! ### Accuracy specialization -/

/-- Expected correctness utility is exactly task accuracy. -/
lemma expectedUtility_correctnessUtility {A : Type*} (p : PMF Ω) (target prediction : Ω → A) :
    expectedUtility p (correctnessUtility target prediction) = accuracy p target prediction := by
  unfold expectedUtility accuracy correctnessUtility
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : target ω = prediction ω <;> simp [h]

/-- The accuracy lower bound is the utility lower bound specialized to correctness. -/
lemma accuracy_nonneg_of_utility {A : Type*} (p : PMF Ω) (target prediction : Ω → A) :
    0 ≤ accuracy p target prediction := by
  rw [← expectedUtility_correctnessUtility]
  exact expectedUtility_nonneg p (correctnessUtility_nonneg _ _)

/-- The accuracy upper bound is the utility upper bound specialized to correctness. -/
lemma accuracy_le_one_of_utility {A : Type*} (p : PMF Ω) (target prediction : Ω → A) :
    accuracy p target prediction ≤ 1 := by
  rw [← expectedUtility_correctnessUtility]
  exact expectedUtility_le_of_forall_le p (correctnessUtility_le_one _ _)

/-! ### Utility efficiency -/

/-- Expected task-weighted utility per unit scalar cost. -/
def expectedUtilityEfficiency (p : PMF Ω) (u : Ω → ℝ) (cost : ComputeCost) : ℝ :=
  efficiency (expectedUtility p u) cost

lemma expectedUtilityEfficiency_nonneg (p : PMF Ω) {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω)
    (cost : ComputeCost) (hf : 0 ≤ cost.flops) (hr : 0 ≤ cost.memoryReads)
    (hw : 0 ≤ cost.memoryWrites) : 0 ≤ expectedUtilityEfficiency p u cost :=
  efficiency_nonneg (expectedUtility_nonneg p hu) cost hf hr hw

/-- Utility efficiency is linear in the utility assignment (`add_div` holds
unconditionally in a division ring, even at zero cost). -/
lemma expectedUtilityEfficiency_add (p : PMF Ω) (u v : Ω → ℝ) (cost : ComputeCost) :
    expectedUtilityEfficiency p (fun ω => u ω + v ω) cost =
    expectedUtilityEfficiency p u cost + expectedUtilityEfficiency p v cost := by
  simp only [expectedUtilityEfficiency, efficiency, expectedUtility_add, add_div]

/-- Accuracy per cost is expected correctness utility per cost. -/
lemma expectedUtilityEfficiency_correctnessUtility {A : Type*} (p : PMF Ω)
    (target prediction : Ω → A) (cost : ComputeCost) :
    expectedUtilityEfficiency p (correctnessUtility target prediction) cost =
    accuracyEfficiency p target prediction cost := by
  rw [expectedUtilityEfficiency, accuracyEfficiency, expectedUtility_correctnessUtility]

/-! ### Marginal training-utility efficiency -/

/-- Expected utility gain from replacing utility assignment `before` by `after`. -/
def trainingUtilityGain (p : PMF Ω) (before after : Ω → ℝ) : ℝ :=
  expectedUtility p after - expectedUtility p before

/-- The gain is the expected utility of the pointwise difference. -/
lemma trainingUtilityGain_eq_expectedUtility_sub (p : PMF Ω) (before after : Ω → ℝ) :
    trainingUtilityGain p before after = expectedUtility p (fun ω => after ω - before ω) := by
  rw [trainingUtilityGain, expectedUtility_sub]

/-- Marginal training utility per unit training cost; negative gains are allowed.
This scores utility gain, not information gain. -/
def marginalTrainingUtilityEfficiency (p : PMF Ω) (before after : Ω → ℝ)
    (cost : ComputeCost) : ℝ :=
  efficiency (trainingUtilityGain p before after) cost

/-- Accuracy-gain specialization: correctness utility recovers the accuracy difference. -/
lemma trainingUtilityGain_correctnessUtility {A : Type*} (p : PMF Ω)
    (target : Ω → A) (before after : Ω → A) :
    trainingUtilityGain p (correctnessUtility target before) (correctnessUtility target after) =
    accuracy p target after - accuracy p target before := by
  rw [trainingUtilityGain, expectedUtility_correctnessUtility, expectedUtility_correctnessUtility]

/-- Retraining that does not change the utility assignment has zero gain. -/
lemma trainingUtilityGain_self (p : PMF Ω) (u : Ω → ℝ) :
    trainingUtilityGain p u u = 0 := by
  rw [trainingUtilityGain, sub_self]

end Finite

/-! ## Componentwise Pareto dominance -/

/-- `a` componentwise Pareto-dominates `b` in cost when every cost counter of `a`
is at most the corresponding counter of `b`. -/
def CostParetoDominates (a b : ComputeCost) : Prop :=
  a.flops ≤ b.flops ∧ a.memoryReads ≤ b.memoryReads ∧ a.memoryWrites ≤ b.memoryWrites

lemma costParetoDominates_refl (a : ComputeCost) : CostParetoDominates a a :=
  ⟨le_rfl, le_rfl, le_rfl⟩

lemma costParetoDominates_trans {a b c : ComputeCost} (hab : CostParetoDominates a b)
    (hbc : CostParetoDominates b c) : CostParetoDominates a c :=
  ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.trans hbc.2.2⟩

lemma costParetoDominates_antisymm {a b : ComputeCost} (hab : CostParetoDominates a b)
    (hba : CostParetoDominates b a) : a = b := by
  simp only [CostParetoDominates] at hab hba
  rcases a with ⟨af, ar, aw⟩
  rcases b with ⟨bf, br, bw⟩
  have hf : af = bf := le_antisymm hab.1 hba.1
  have hr : ar = br := le_antisymm hab.2.1 hba.2.1
  have hw : aw = bw := le_antisymm hab.2.2 hba.2.2
  subst hf
  subst hr
  subst hw
  rfl

/-- Strict dominance: every counter `≤` and at least one counter `<`. -/
def CostParetoDominatesStrict (a b : ComputeCost) : Prop :=
  CostParetoDominates a b ∧
    (a.flops < b.flops ∨ a.memoryReads < b.memoryReads ∨ a.memoryWrites < b.memoryWrites)

/-- Componentwise dominance implies scalar total-cost dominance; no nonnegativity
of the counters is needed because the sum of `≤` inequalities is `≤`. -/
lemma totalCost_le_totalCost_of_dominates {a b : ComputeCost} (h : CostParetoDominates a b) :
    totalCost a ≤ totalCost b := by
  rcases h with ⟨hf, hr, hw⟩
  unfold totalCost
  linarith

/-- Strict componentwise dominance gives a strict scalar total-cost decrease. -/
lemma totalCost_lt_totalCost_of_dominatesStrict {a b : ComputeCost}
    (h : CostParetoDominatesStrict a b) : totalCost a < totalCost b := by
  rcases h with ⟨⟨hf, hr, hw⟩, hlt⟩
  rcases hlt with h1 | h2 | h3 <;> unfold totalCost <;> linarith

/-- At fixed nonnegative value, a componentwise-dominating (cheaper) cost is at
least as efficient, provided the cheaper cost has positive total. -/
lemma efficiency_le_efficiency_of_dominates {value : ℝ} (hv : 0 ≤ value) {a b : ComputeCost}
    (h : CostParetoDominates a b) (ha : 0 < totalCost a) :
    efficiency value b ≤ efficiency value a :=
  efficiency_le_of_totalCost_le hv a b ha (totalCost_le_totalCost_of_dominates h)

/-- Expected utility efficiency inherits the cost-dominance ordering. -/
lemma expectedUtilityEfficiency_le_of_dominates [Fintype Ω] (p : PMF Ω) {u : Ω → ℝ}
    (hu : ∀ ω, 0 ≤ u ω) {a b : ComputeCost} (h : CostParetoDominates a b)
    (ha : 0 < totalCost a) :
    expectedUtilityEfficiency p u b ≤ expectedUtilityEfficiency p u a :=
  efficiency_le_efficiency_of_dominates (expectedUtility_nonneg p hu) h ha

/-! ### Utility-cost pairs -/

/-- A predictor scored by expected utility together with its compute cost. -/
structure ScoredPredictor where
  utility : ℝ
  cost : ComputeCost

/-- `a` Pareto-dominates `b` when `a` delivers at least the utility of `b` at
componentwise no greater cost. -/
def PredictorParetoDominates (a b : ScoredPredictor) : Prop :=
  b.utility ≤ a.utility ∧ CostParetoDominates a.cost b.cost

lemma predictorParetoDominates_refl (a : ScoredPredictor) : PredictorParetoDominates a a :=
  ⟨le_rfl, costParetoDominates_refl _⟩

lemma predictorParetoDominates_trans {a b c : ScoredPredictor}
    (hab : PredictorParetoDominates a b) (hbc : PredictorParetoDominates b c) :
    PredictorParetoDominates a c :=
  ⟨hbc.1.trans hab.1, costParetoDominates_trans hab.2 hbc.2⟩

/-- A dominating predictor is at least as utility-efficient as the dominated one,
when the dominated utility is nonnegative and the dominating cost is positive. -/
lemma utility_per_cost_le_of_predictorDominates {a b : ScoredPredictor}
    (h : PredictorParetoDominates a b) (hb : 0 ≤ b.utility) (ha : 0 < totalCost a.cost) :
    b.utility / totalCost b.cost ≤ a.utility / totalCost a.cost := by
  have hcost : totalCost a.cost ≤ totalCost b.cost := totalCost_le_totalCost_of_dominates h.2
  have hbpos : 0 < totalCost b.cost := lt_of_lt_of_le ha hcost
  have hautil : 0 ≤ a.utility := hb.trans h.1
  calc
    b.utility / totalCost b.cost ≤ a.utility / totalCost b.cost := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h.1 (inv_nonneg.mpr (le_of_lt hbpos))
    _ ≤ a.utility / totalCost a.cost :=
      div_le_div_of_nonneg_left hautil ha hcost

/-- Package an expected utility and a cost as a scored predictor. -/
def scoredPredictor [Fintype Ω] (p : PMF Ω) (u : Ω → ℝ) (cost : ComputeCost) : ScoredPredictor :=
  ⟨expectedUtility p u, cost⟩

/-! ## Worked micro-examples (evidence label: exact symbolic checks) -/

section Examples

/-- Four equally likely tasks, as in `EntropyAIExample`. -/
def uniformFour : PMF (Fin 4) := PMF.uniformOfFintype (Fin 4)

lemma prob_uniformFour (i : Fin 4) : prob uniformFour i = 1 / 4 := by
  rw [prob, uniformFour, PMF.uniformOfFintype_apply]
  norm_num [ENNReal.toReal_inv]

/-- Expected utility of "pay 1 on the first two tasks" is one half. -/
example : expectedUtility uniformFour (fun i => if i.val < 2 then (1 : ℝ) else 0) = 1 / 2 := by
  unfold expectedUtility
  simp [prob_uniformFour, Fin.sum_univ_four]
  norm_num

/-- Correctness utility of the perfect predictor has expected utility one. -/
example : expectedUtility uniformFour
    (correctnessUtility (fun _ : Fin 4 => (0 : Fin 2)) (fun _ => 0)) = 1 := by
  rw [expectedUtility_correctnessUtility]
  exact accuracy_perfect uniformFour _

/-- A componentwise-cheaper cost dominates a dearer one. -/
example : CostParetoDominates (⟨1, 0, 0⟩ : ComputeCost) ⟨3, 1, 0⟩ := by
  unfold CostParetoDominates
  norm_num

/-- Dominance orders the scalar total cost. -/
example : totalCost (⟨1, 0, 0⟩ : ComputeCost) ≤ totalCost ⟨3, 1, 0⟩ :=
  totalCost_le_totalCost_of_dominates (by unfold CostParetoDominates; norm_num)

end Examples

end EntropyAI
