/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.AtomicEntropy
import HolarchicAnalysis.RealEntropy

/-!
# Finite task spaces for AI training and inference

A task instance `ω` is drawn from an empirical probability mass function `p`.
The discrete σ-algebra makes every task instance visible. An observable `f`
can be a tokenizer, a feature map, a target label, or a model prediction.

The repository's pointwise extropy is surprisal: on a finite task space it is
`-log` of the probability of the observed fiber. Its expectation is Shannon
entropy. Task utility and compute cost are kept separate from information.
-/

noncomputable section

set_option linter.style.openClassical false

open scoped Classical

namespace EntropyAI

open Set MeasureTheory ENNReal
open Entropy.Defs

variable {Ω : Type*}

/-! ## Probability and cost primitives -/

/-- The real-valued probability of a task instance. -/
def prob (p : PMF Ω) (ω : Ω) : ℝ := (p ω).toReal

lemma prob_nonneg (p : PMF Ω) (ω : Ω) : 0 ≤ prob p ω :=
  ENNReal.toReal_nonneg

lemma prob_le_one (p : PMF Ω) (ω : Ω) : prob p ω ≤ 1 := by
  have h := (ENNReal.toReal_le_toReal (PMF.apply_ne_top p ω) ENNReal.one_ne_top).2
    (PMF.coe_le_one p ω)
  simpa [prob] using h

/-- Physical work counters; units must be normalized before forming a sum. -/
structure ComputeCost where
  flops : ℝ
  memoryReads : ℝ
  memoryWrites : ℝ

/-- A scalar cost score. For hardware comparisons, report the components too. -/
def totalCost (c : ComputeCost) : ℝ := c.flops + c.memoryReads + c.memoryWrites

/-- Delivered value per unit scalar cost. Lean maps division by zero to zero;
meaningful cost comparisons therefore assume positive cost. -/
def efficiency (value : ℝ) (c : ComputeCost) : ℝ := value / totalCost c

lemma efficiency_nonneg {value : ℝ} (hv : 0 ≤ value) (c : ComputeCost)
    (hf : 0 ≤ c.flops) (hr : 0 ≤ c.memoryReads) (hw : 0 ≤ c.memoryWrites) :
    0 ≤ efficiency value c := by
  apply div_nonneg hv
  unfold totalCost
  linarith

/-- At fixed nonnegative value, lower scalar cost gives at least as much efficiency. -/
lemma efficiency_le_of_totalCost_le {value : ℝ} (hv : 0 ≤ value)
    (cheap expensive : ComputeCost) (hcheap : 0 < totalCost cheap)
    (h : totalCost cheap ≤ totalCost expensive) :
    efficiency value expensive ≤ efficiency value cheap := by
  exact div_le_div_of_nonneg_left hv hcheap h

/-- `f` refines `g` when `g` is a function of `f`. -/
def Refines {A B : Type*} (f : Ω → A) (g : Ω → B) : Prop :=
  ∃ h : A → B, g = h ∘ f

/-! ## Finite task distributions and observables -/

section Finite

variable [Fintype Ω]

/-- Construct a PMF on a finite type from weights summing to one. -/
def ofFintype (w : Ω → ℝ≥0∞) (h : ∑ ω, w ω = 1) : PMF Ω :=
  ⟨w, by rw [← h]; exact hasSum_fintype w⟩

lemma sum_prob (p : PMF Ω) : ∑ ω, prob p ω = 1 := by
  have h : (∑ ω, p ω) = 1 := by
    calc
      (∑ ω, p ω) = ∑' ω, p ω := (tsum_fintype (fun ω => p ω)).symm
      _ = 1 := PMF.tsum_coe p
  calc
    ∑ ω, prob p ω = (∑ ω, p ω).toReal := by
      symm
      apply ENNReal.toReal_sum
      intro a _
      exact PMF.apply_ne_top p a
    _ = 1 := by rw [h, ENNReal.toReal_one]

/-- Probability of the fiber on which observable `f` has value `a`. -/
noncomputable def outputProb {A : Type*} (p : PMF Ω) (f : Ω → A) (a : A) : ℝ :=
  ∑ ω, if f ω = a then prob p ω else 0

lemma outputProb_nonneg {A : Type*} (p : PMF Ω) (f : Ω → A) (a : A) :
    0 ≤ outputProb p f a := by
  unfold outputProb
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact prob_nonneg p ω
  · exact le_rfl

lemma outputProb_eq_sum_filter {A : Type*} (p : PMF Ω) (f : Ω → A) (a : A) :
    outputProb p f a = ∑ ω with f ω = a, prob p ω := by
  rw [outputProb, Finset.sum_filter]

lemma outputProb_pos_of_prob_pos {A : Type*} (p : PMF Ω) (f : Ω → A) (x : Ω)
    (hx : 0 < prob p x) : 0 < outputProb p f (f x) := by
  unfold outputProb
  apply Finset.sum_pos'
  · intro ω _
    split_ifs
    · exact prob_nonneg p ω
    · exact le_rfl
  · exact ⟨x, Finset.mem_univ x, by simpa using hx⟩

/-- Information revealed by observing `f x`, in nats. -/
noncomputable def surprisal {A : Type*} (p : PMF Ω) (f : Ω → A) (x : Ω) : ℝ :=
  -Real.log (outputProb p f (f x))

/-- Expected surprisal of an observable, in nats. -/
noncomputable def expectedSurprisal {A : Type*} (p : PMF Ω) (f : Ω → A) : ℝ :=
  ∑ ω, prob p ω * surprisal p f ω

/-- Shannon entropy of a finite real-valued distribution, in nats.
Zero-probability terms contribute zero because `Real.log 0 = 0` in mathlib. -/
noncomputable def shannonEntropy {A : Type*} [Fintype A] (q : A → ℝ) : ℝ :=
  ∑ a, -q a * Real.log (q a)

/-- Expected surprisal is the Shannon entropy of the pushforward distribution. -/
lemma expectedSurprisal_eq_shannonEntropy {A : Type*} [Fintype A] (p : PMF Ω) (f : Ω → A) :
    expectedSurprisal p f = shannonEntropy (outputProb p f) := by
  unfold expectedSurprisal shannonEntropy
  calc
    ∑ ω, prob p ω * surprisal p f ω =
        ∑ a, ∑ ω with f ω = a, prob p ω * surprisal p f ω := by
      symm
      apply Finset.sum_fiberwise
    _ = ∑ a, (∑ ω with f ω = a, prob p ω) * (-Real.log (outputProb p f a)) := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        ∑ ω with f ω = a, prob p ω * surprisal p f ω =
            ∑ ω with f ω = a, prob p ω * (-Real.log (outputProb p f a)) := by
          apply Finset.sum_congr rfl
          intro ω hω
          have hfa : f ω = a := by simpa using hω
          simp [surprisal, hfa]
        _ = (∑ ω with f ω = a, prob p ω) * (-Real.log (outputProb p f a)) := by
          rw [Finset.sum_mul]
    _ = ∑ a, -outputProb p f a * Real.log (outputProb p f a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← outputProb_eq_sum_filter]
      ring

/-! ### Task utility is not raw extropy -/

/-- Fraction of task instances on which the prediction equals the target. -/
noncomputable def accuracy {A : Type*} (p : PMF Ω) (target prediction : Ω → A) : ℝ :=
  ∑ ω, if target ω = prediction ω then prob p ω else 0

lemma accuracy_nonneg {A : Type*} (p : PMF Ω) (target prediction : Ω → A) :
    0 ≤ accuracy p target prediction := by
  unfold accuracy
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact prob_nonneg p ω
  · exact le_rfl

lemma accuracy_le_one {A : Type*} (p : PMF Ω) (target prediction : Ω → A) :
    accuracy p target prediction ≤ 1 := by
  calc
    accuracy p target prediction ≤ ∑ ω, prob p ω := by
      apply Finset.sum_le_sum
      intro ω _
      split_ifs
      · exact le_rfl
      · exact prob_nonneg p ω
    _ = 1 := sum_prob p

lemma accuracy_perfect {A : Type*} (p : PMF Ω) (target : Ω → A) :
    accuracy p target target = 1 := by
  simp [accuracy, sum_prob]

/-! ### Training as observable refinement -/

lemma outputProb_le_outputProb_of_refines {A B : Type*} (p : PMF Ω)
    {f : Ω → A} {g : Ω → B} (h : Refines f g) (x : Ω) :
    outputProb p f (f x) ≤ outputProb p g (g x) := by
  obtain ⟨k, rfl⟩ := h
  unfold outputProb
  apply Finset.sum_le_sum
  intro ω _
  by_cases hω : f ω = f x
  · simp [hω]
  · simp only [hω, ite_false, Function.comp_apply]
    split_ifs
    · exact prob_nonneg p ω
    · exact le_rfl

lemma outputProb_pos_of_refines {A B : Type*} (p : PMF Ω)
    {f : Ω → A} {g : Ω → B} (h : Refines f g) (x : Ω)
    (hf : 0 < outputProb p f (f x)) : 0 < outputProb p g (g x) :=
  lt_of_lt_of_le hf (outputProb_le_outputProb_of_refines p h x)

lemma surprisal_le_surprisal_of_refines {A B : Type*} (p : PMF Ω)
    {f : Ω → A} {g : Ω → B} (h : Refines f g) (x : Ω)
    (hf : 0 < outputProb p f (f x)) :
    surprisal p g x ≤ surprisal p f x := by
  unfold surprisal
  exact neg_le_neg (Real.log_le_log hf (outputProb_le_outputProb_of_refines p h x))

/-- Refinement increases expected revealed information, not necessarily task utility. -/
lemma expectedSurprisal_le_expectedSurprisal_of_refines {A B : Type*} (p : PMF Ω)
    {f : Ω → A} {g : Ω → B} (h : Refines f g)
    (hf : ∀ x, 0 < outputProb p f (f x)) :
    expectedSurprisal p g ≤ expectedSurprisal p f := by
  unfold expectedSurprisal
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (surprisal_le_surprisal_of_refines p h x (hf x))
    (prob_nonneg p x)

/-! ### Mutual information delivered by a prediction -/

/-- `I(target; prediction) = H(target) + H(prediction) - H(target, prediction)`. -/
noncomputable def mutualInformation {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (target : Ω → A) (prediction : Ω → B) : ℝ :=
  expectedSurprisal p target + expectedSurprisal p prediction -
    expectedSurprisal p (fun ω => (target ω, prediction ω))

lemma expectedSurprisal_const {A : Type*} (p : PMF Ω) (b : A) :
    expectedSurprisal p (fun _ => b) = 0 := by
  unfold expectedSurprisal surprisal
  have hprob : outputProb p (fun _ : Ω => b) b = 1 := by
    simp [outputProb, sum_prob]
  simp [hprob]

lemma outputProb_pair_const_self {A B : Type*} (p : PMF Ω) (target : Ω → A)
    (b : B) (x : Ω) :
    outputProb p (fun ω => (target ω, b)) (target x, b) = outputProb p target (target x) := by
  unfold outputProb
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : target ω = target x <;> simp [h]

lemma expectedSurprisal_pair_const {A B : Type*} (p : PMF Ω) (target : Ω → A) (b : B) :
    expectedSurprisal p (fun ω => (target ω, b)) = expectedSurprisal p target := by
  unfold expectedSurprisal
  apply Finset.sum_congr rfl
  intro x _
  rw [surprisal, surprisal, outputProb_pair_const_self]

/-- A constant prediction delivers no mutual information about the target. -/
lemma mutualInformation_const {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (target : Ω → A) (b : B) :
    mutualInformation p target (fun _ => b) = 0 := by
  unfold mutualInformation
  rw [expectedSurprisal_const, expectedSurprisal_pair_const]
  ring

lemma outputProb_comp_injective_self {A B : Type*} (p : PMF Ω) (target : Ω → A)
    (g : A → B) (hg : Function.Injective g) (x : Ω) :
    outputProb p (g ∘ target) (g (target x)) = outputProb p target (target x) := by
  unfold outputProb
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : target ω = target x
  · simp [h]
  · have hgne : g (target ω) ≠ g (target x) := fun heq => h (hg heq)
    simp [h, hgne]

lemma expectedSurprisal_comp_injective {A B : Type*} (p : PMF Ω) (target : Ω → A)
    (g : A → B) (hg : Function.Injective g) :
    expectedSurprisal p (g ∘ target) = expectedSurprisal p target := by
  unfold expectedSurprisal
  apply Finset.sum_congr rfl
  intro x _
  simp only [surprisal, Function.comp_apply]
  rw [outputProb_comp_injective_self p target g hg]

lemma outputProb_pair_comp_self {A B : Type*} (p : PMF Ω) (target : Ω → A)
    (g : A → B) (x : Ω) :
    outputProb p (fun ω => (target ω, g (target ω))) (target x, g (target x)) =
      outputProb p target (target x) := by
  unfold outputProb
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : target ω = target x <;> simp [h]

lemma expectedSurprisal_pair_comp {A B : Type*} (p : PMF Ω) (target : Ω → A)
    (g : A → B) :
    expectedSurprisal p (fun ω => (target ω, g (target ω))) = expectedSurprisal p target := by
  unfold expectedSurprisal
  apply Finset.sum_congr rfl
  intro x _
  rw [surprisal, surprisal, outputProb_pair_comp_self]

/-- Every injective recoding of the target has full mutual information—even an
invertible recoding that is always wrong as an answer. -/
lemma mutualInformation_comp_injective {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (target : Ω → A) (g : A → B) (hg : Function.Injective g) :
    mutualInformation p target (g ∘ target) = expectedSurprisal p target := by
  unfold mutualInformation
  rw [expectedSurprisal_comp_injective p target g hg]
  simp only [Function.comp_apply]
  rw [expectedSurprisal_pair_comp p target g]
  ring

/-- A perfect prediction delivers all the target's entropy as mutual information. -/
lemma mutualInformation_perfect {A : Type*} [Fintype A]
    (p : PMF Ω) (target : Ω → A) :
    mutualInformation p target target = expectedSurprisal p target := by
  have h := mutualInformation_comp_injective p target (fun a : A => a) (fun _ _ h => h)
  simpa [Function.comp_def] using h

/-- Mutual information per unit inference cost; this is not task utility per cost. -/
noncomputable def informationEfficiency {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (target : Ω → A) (prediction : Ω → B) (cost : ComputeCost) : ℝ :=
  efficiency (mutualInformation p target prediction) cost

/-- Task accuracy per unit inference cost. -/
noncomputable def accuracyEfficiency {A : Type*} (p : PMF Ω)
    (target prediction : Ω → A) (cost : ComputeCost) : ℝ :=
  efficiency (accuracy p target prediction) cost

/-- Validation-information gain per unit training cost; negative gains are allowed.
This is an information diagnostic, not a task-utility gain. -/
noncomputable def trainingInformationEfficiency {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (target : Ω → A) (before after : Ω → B) (cost : ComputeCost) : ℝ :=
  efficiency (mutualInformation p target after - mutualInformation p target before) cost

end Finite

/-! ## Measure-theoretic bridge -/

section MeasurableFinite

variable [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

lemma toMeasure_functionalClass_eq_sum {A : Type*} (p : PMF Ω) (f : Ω → A) (x : Ω) :
    p.toMeasure (functionalEquivalenceClass x f) =
      ∑ ω, if f ω = f x then p ω else 0 := by
  rw [PMF.toMeasure_apply_fintype]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : f ω = f x <;> simp [functionalEquivalenceClass, h]

lemma outputProb_eq_toReal_measure {A : Type*} (p : PMF Ω) (f : Ω → A) (x : Ω) :
    outputProb p f (f x) = (p.toMeasure (functionalEquivalenceClass x f)).toReal := by
  rw [toMeasure_functionalClass_eq_sum]
  calc
    outputProb p f (f x) = ∑ ω, (if f ω = f x then p ω else 0).toReal := by
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : f ω = f x <;> simp [prob, h]
    _ = (∑ ω, if f ω = f x then p ω else 0).toReal := by
      symm
      apply ENNReal.toReal_sum
      intro a _
      by_cases h : f a = f x <;> simp [h, PMF.apply_ne_top]

/-- On a finite PMF, the repository's extropy is exactly pointwise surprisal. -/
lemma extropy_toReal_eq_surprisal {A : Type*} (p : PMF Ω) (f : Ω → A) (x : Ω)
    (hx : 0 < outputProb p f (f x)) :
    (extropy (inferInstance : MeasurableSpace Ω) x f p.toMeasure).toReal = surprisal p f x := by
  have hmeasure_pos : 0 < p.toMeasure (functionalEquivalenceClass x f) := by
    rw [outputProb_eq_toReal_measure] at hx
    exact (ENNReal.toReal_pos_iff.mp hx).1
  have hmeasure_ne_zero : p.toMeasure (functionalEquivalenceClass x f) ≠ 0 :=
    ne_of_gt hmeasure_pos
  have hmeasure_ne_top : p.toMeasure (functionalEquivalenceClass x f) ≠ ⊤ :=
    AtomicEntropy.toMeasure_ne_top p _
  unfold extropy surprisal
  rw [AtomicEntropy.toMeasure_univ]
  have hdiv0 : (1 : ℝ≥0∞) / p.toMeasure (functionalEquivalenceClass x f) ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨one_ne_zero, hmeasure_ne_top⟩
  have hdivT : (1 : ℝ≥0∞) / p.toMeasure (functionalEquivalenceClass x f) ≠ ⊤ :=
    ENNReal.div_ne_top one_ne_top hmeasure_ne_zero
  rw [ENNReal.log_pos_real hdiv0 hdivT]
  simp only [EReal.toReal_coe, ENNReal.toReal_div, ENNReal.toReal_one]
  rw [← outputProb_eq_toReal_measure]
  simp [one_div, Real.log_inv]

/-- Expected repository extropy over the empirical task distribution. -/
noncomputable def expectedExtropy {A : Type*} (p : PMF Ω) (f : Ω → A) : ℝ :=
  ∑ ω, prob p ω * (extropy (inferInstance : MeasurableSpace Ω) ω f p.toMeasure).toReal

lemma expectedExtropy_eq_expectedSurprisal {A : Type*} (p : PMF Ω) (f : Ω → A)
    (hpos : ∀ ω, 0 < outputProb p f (f ω)) :
    expectedExtropy p f = expectedSurprisal p f := by
  unfold expectedExtropy expectedSurprisal
  apply Finset.sum_congr rfl
  intro ω _
  rw [extropy_toReal_eq_surprisal p f ω (hpos ω)]

/-- Expected extropy combines the Shannon bridge with refinement monotonicity. -/
lemma expectedExtropy_eq_shannonEntropy {A : Type*} [Fintype A] (p : PMF Ω) (f : Ω → A)
    (hpos : ∀ ω, 0 < outputProb p f (f ω)) :
    expectedExtropy p f = shannonEntropy (outputProb p f) := by
  rw [expectedExtropy_eq_expectedSurprisal p f hpos,
    expectedSurprisal_eq_shannonEntropy]

lemma expectedExtropy_le_expectedExtropy_of_refines {A B : Type*} (p : PMF Ω)
    {f : Ω → A} {g : Ω → B} (h : Refines f g)
    (hf : ∀ x, 0 < outputProb p f (f x)) :
    expectedExtropy p g ≤ expectedExtropy p f := by
  have hg : ∀ x, 0 < outputProb p g (g x) :=
    fun x => outputProb_pos_of_refines p h x (hf x)
  rw [expectedExtropy_eq_expectedSurprisal p g hg,
    expectedExtropy_eq_expectedSurprisal p f hf]
  exact expectedSurprisal_le_expectedSurprisal_of_refines p h hf

end MeasurableFinite

section Measurable

variable [MeasurableSpace Ω]

/-- The repository's pointwise extropy is monotone under refinement. -/
lemma extropy_le_extropy_of_refines {A B : Type*} (p : PMF Ω)
    {f : Ω → A} {g : Ω → B} (h : Refines f g) (x : Ω) :
    extropy (inferInstance : MeasurableSpace Ω) x g p.toMeasure ≤
      extropy (inferInstance : MeasurableSpace Ω) x f p.toMeasure :=
  RealEntropy.extropy_le_of_refines (inferInstance : MeasurableSpace Ω) x f g h p.toMeasure

end Measurable

end EntropyAI
