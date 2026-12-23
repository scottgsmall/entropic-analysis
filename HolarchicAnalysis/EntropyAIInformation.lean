/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.EntropyAI

/-!
# Finite mutual information: nonnegativity, symmetry, and data processing

This module develops the finite information theory of the task-space
observables defined in `HolarchicAnalysis.EntropyAI`.  Throughout, `p` is an
empirical probability mass function on a finite task space `Ω`, and
`target : Ω → A`, `prediction : Ω → B` are observables with finite codomains.
All results are proved directly over finite sums in the `ℝ`-valued vocabulary
of `EntropyAI`; no measure-theoretic bridge is needed.

Main results:

* `mutualInformation_postprocess_le` — the **general deterministic
  data-processing inequality (DPI)**: post-processing an arbitrary prediction
  cannot increase mutual information,
  `I(target; g ∘ prediction) ≤ I(target; prediction)` for any `g : B → C`.
  Proved by writing both sides as finite KL sums (`mutualInformation_eq_klSum`),
  regrouping the processed sum onto the original joint cells
  (`sum_jointProb_postprocess_grouping`), and applying the finite log-sum
  inequality `log_sum_nonneg` to the cell-wise difference.
* `mutualInformation_nonneg` — `0 ≤ I(target; prediction)`.  Proved by
  identifying mutual information with the finite Kullback–Leibler divergence
  of the joint output distribution from the product of its marginals
  (`mutualInformation_eq_klSum`) and applying `log_sum_nonneg`.
* `mutualInformation_symm` — `I(target; prediction) = I(prediction; target)`.
* `mutualInformation_targetRecoding_le` /
  `mutualInformation_targetRecoding_chain_le` — **narrow-scope** corollaries
  for deterministic recodings *of the target*
  (`I(target; g ∘ target) ≤ I(target; target)`).  These are not general DPI;
  the general post-processing DPI is `mutualInformation_postprocess_le`.
* `mutualInformation_le_expectedSurprisal_target` /
  `mutualInformation_le_expectedSurprisal_prediction` — the classical bounds
  `0 ≤ I(target; prediction) ≤ min (H target) (H prediction)`.

Zero-probability cells are handled explicitly throughout.  Mathlib's
conventions `Real.log 0 = 0` and `x / 0 = 0` make every `q log q` term with
`q = 0` contribute `0`, matching the information-theoretic convention
`0 log 0 = 0`.  The one genuinely divergent case — a positive joint cell whose
marginal product vanishes — is excluded by `jointProb_pos_imp`: a positive
joint cell forces both marginals positive, so the support of the joint
distribution is contained in the support of the product of marginals.  This is
exactly the support hypothesis `log_sum_nonneg` requires; without it, Lean's
`q i / 0 = 0` convention would silently zero out a divergent cell.

Scope and remaining limitations (honest evidence labels):

* The DPI `mutualInformation_postprocess_le` covers deterministic
  post-processing `g ∘ prediction` of an arbitrary prediction.  Stochastic
  channels and fully general Markov-chain DPI with an intermediate random
  variable are not stated here.
* A bridge to mathlib's `InformationTheory.klDiv` (which lives in `ℝ≥0∞` and
  ships with `klDiv_map_le`) is left as future work; the direct finite route
  taken here keeps every statement in `ℝ`.
-/

noncomputable section

set_option linter.style.openClassical false

open scoped Classical

namespace EntropyAI

variable {Ω : Type*} [Fintype Ω]

/-! ## Output distributions are probability distributions -/

section OutputDistribution

variable {A : Type*} [Fintype A]

/-- The output (pushforward) distribution of any observable sums to one. -/
lemma sum_outputProb (p : PMF Ω) (f : Ω → A) : ∑ a, outputProb p f a = 1 := by
  calc
    ∑ a, outputProb p f a = ∑ a, ∑ ω with f ω = a, prob p ω :=
      Finset.sum_congr rfl fun a _ => by rw [outputProb_eq_sum_filter]
    _ = ∑ ω, prob p ω := by
      apply Finset.sum_fiberwise
    _ = 1 := sum_prob p

/-- The `x log x` sum of an output distribution is the negative expected
surprisal.  Zero cells contribute `0` because `Real.log 0 = 0`. -/
lemma sum_outputProb_mul_log (p : PMF Ω) (f : Ω → A) :
    ∑ a, outputProb p f a * Real.log (outputProb p f a) = -expectedSurprisal p f := by
  rw [expectedSurprisal_eq_shannonEntropy p f]
  unfold shannonEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Expected value of a function of an observable.** Summing `φ` against the
output distribution of `f` equals the expected value over task instances:
`∑ j, outputProb p f j * φ j = ∑ ω, prob p ω * φ (f ω)`. -/
lemma sum_outputProb_mul {κ : Type*} [Fintype κ] (p : PMF Ω) (f : Ω → κ) (φ : κ → ℝ) :
    ∑ j, outputProb p f j * φ j = ∑ ω, prob p ω * φ (f ω) := by
  calc
    ∑ j, outputProb p f j * φ j = ∑ j, (∑ ω with f ω = j, prob p ω) * φ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [outputProb_eq_sum_filter]
    _ = ∑ j, ∑ ω with f ω = j, prob p ω * φ j := by
      simp_rw [Finset.sum_mul]
    _ = ∑ j, ∑ ω with f ω = j, prob p ω * φ (f ω) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω hω => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [hω]
    _ = ∑ ω, prob p ω * φ (f ω) := by
      apply Finset.sum_fiberwise

end OutputDistribution

/-! ## Joint and marginal output probabilities -/

section JointDistribution

variable {A B : Type*} [Fintype A] [Fintype B]
  (p : PMF Ω) (target : Ω → A) (prediction : Ω → B)

/-- Joint output probability of the target value `a` and prediction value `b`. -/
noncomputable def jointProb (a : A) (b : B) : ℝ :=
  outputProb p (fun ω => (target ω, prediction ω)) (a, b)

omit [Fintype A] [Fintype B] in
lemma jointProb_nonneg (a : A) (b : B) : 0 ≤ jointProb p target prediction a b :=
  outputProb_nonneg _ _ _

omit [Fintype A] [Fintype B] in
/-- A joint cell is bounded by the target marginal cell: the joint fiber is
contained in the target fiber. -/
lemma jointProb_le_targetProb (a : A) (b : B) :
    jointProb p target prediction a b ≤ outputProb p target a := by
  unfold jointProb
  rw [outputProb_eq_sum_filter, outputProb_eq_sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact congrArg Prod.fst hω
  · intro ω _ _
    exact prob_nonneg p ω

omit [Fintype A] [Fintype B] in
/-- A joint cell is bounded by the prediction marginal cell: the joint fiber is
contained in the prediction fiber. -/
lemma jointProb_le_predProb (a : A) (b : B) :
    jointProb p target prediction a b ≤ outputProb p prediction b := by
  unfold jointProb
  rw [outputProb_eq_sum_filter, outputProb_eq_sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact congrArg Prod.snd hω
  · intro ω _ _
    exact prob_nonneg p ω

omit [Fintype A] [Fintype B] in
/-- A positive joint cell forces both marginal cells positive: the joint
support is contained in the product of the marginal supports.  This is the
support condition that keeps the finite KL divergence finite. -/
lemma jointProb_pos_imp {a : A} {b : B} (h : 0 < jointProb p target prediction a b) :
    0 < outputProb p target a ∧ 0 < outputProb p prediction b := by
  constructor
  · exact lt_of_lt_of_le h (jointProb_le_targetProb p target prediction a b)
  · exact lt_of_lt_of_le h (jointProb_le_predProb p target prediction a b)

omit [Fintype A] in
/-- Summing the joint distribution over the prediction value recovers the
target marginal. -/
lemma sum_jointProb_target (a : A) :
    ∑ b, jointProb p target prediction a b = outputProb p target a := by
  unfold jointProb outputProb
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : target ω = a
  · subst h
    simp [Prod.mk.injEq]
  · simp [h, Prod.mk.injEq]

omit [Fintype B] in
/-- Summing the joint distribution over the target value recovers the
prediction marginal. -/
lemma sum_jointProb_prediction (b : B) :
    ∑ a, jointProb p target prediction a b = outputProb p prediction b := by
  unfold jointProb outputProb
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : prediction ω = b
  · subst h
    simp [Prod.mk.injEq]
  · simp [h, Prod.mk.injEq]

/-- The joint output distribution sums to one. -/
lemma sum_jointProb : ∑ a, ∑ b, jointProb p target prediction a b = 1 := by
  simp_rw [sum_jointProb_target p target prediction]
  exact sum_outputProb p target

/-- The product of the marginals is a probability distribution on `A × B`. -/
lemma sum_marginals_mul :
    ∑ a, ∑ b, (outputProb p target a * outputProb p prediction b) = 1 := by
  calc
    ∑ a, ∑ b, (outputProb p target a * outputProb p prediction b) =
        ∑ a, outputProb p target a * (∑ b, outputProb p prediction b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    _ = ∑ a, outputProb p target a * 1 := by
      simp_rw [sum_outputProb p prediction]
    _ = 1 := by simp [sum_outputProb p target]

end JointDistribution

/-! ## A finite log-sum (Gibbs) inequality -/

section LogSumInequality

variable {ι : Type*} [Fintype ι]

/-- **Finite log-sum inequality (Gibbs' inequality).** Let `q r : ι → ℝ` be
nonnegative with equal totals, and suppose the `q`-support is contained in the
`r`-support (`0 < q i → 0 < r i`).  Then `∑ i, q i * log (q i / r i) ≥ 0`.

This is finite Kullback–Leibler nonnegativity in the `ℝ`-valued vocabulary of
this repository.  Zero cells are handled explicitly:

* if `q i = 0`, the cell contributes `0 * log (0 / r i) = 0` (mathlib's
  `Real.log 0 = 0` convention, matching `0 log 0 = 0`), and the per-cell bound
  `q i - r i ≤ 0` holds because `r i ≥ 0`;
* the divergent case `q i > 0 = r i` is excluded by the support hypothesis —
  without it, Lean's `q i / 0 = 0` convention would silently zero the cell.

The proof applies `Real.one_sub_inv_le_log_of_pos` (i.e. `log x ≤ x - 1`
rearranged) cell-wise and sums. -/
lemma log_sum_nonneg (q r : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i)
    (hsupp : ∀ i, 0 < q i → 0 < r i) (htotal : ∑ i, q i = ∑ i, r i) :
    0 ≤ ∑ i, q i * Real.log (q i / r i) := by
  have hterm (i : ι) : q i - r i ≤ q i * Real.log (q i / r i) := by
    by_cases hqi : q i = 0
    · rw [hqi]
      have h : -r i ≤ 0 := neg_nonpos.mpr (hr i)
      simpa using h
    · have hqpos : 0 < q i := (hq i).lt_of_ne (Ne.symm hqi)
      have hrpos : 0 < r i := hsupp i hqpos
      have hlog : 1 - (q i / r i)⁻¹ ≤ Real.log (q i / r i) :=
        Real.one_sub_inv_le_log_of_pos (div_pos hqpos hrpos)
      have hmul := mul_le_mul_of_nonneg_left hlog (hq i)
      have hleft : q i * (1 - (q i / r i)⁻¹) = q i - r i := by
        rw [mul_sub, mul_one]
        have hinv : q i * (q i / r i)⁻¹ = r i := by
          field_simp [ne_of_gt hqpos, ne_of_gt hrpos]
        rw [hinv]
      rw [hleft] at hmul
      exact hmul
  have hsum : ∑ i, (q i - r i) ≤ ∑ i, q i * Real.log (q i / r i) :=
    Finset.sum_le_sum fun i _ => hterm i
  rw [Finset.sum_sub_distrib, htotal, sub_self] at hsum
  exact hsum

end LogSumInequality

/-! ## Mutual information as a finite KL divergence -/

section MutualInformationKL

variable {A B : Type*} [Fintype A] [Fintype B]
  (p : PMF Ω) (target : Ω → A) (prediction : Ω → B)

/-- The contribution of joint cell `(a, b)` to the KL divergence of the joint
output distribution from the product of its marginals. -/
noncomputable def klCell (a : A) (b : B) : ℝ :=
  jointProb p target prediction a b *
    Real.log (jointProb p target prediction a b /
      (outputProb p target a * outputProb p prediction b))

omit [Fintype A] [Fintype B] in
/-- Each KL cell expands into joint and marginal `x log x` terms.

The expansion is unconditional.  If the joint cell is zero, both sides are `0`
(mathlib's `Real.log 0 = 0` convention).  If it is positive,
`jointProb_pos_imp` supplies the positivity of both marginals needed for
`Real.log_div` and `Real.log_mul`; the divergent case (positive joint cell
with a zero marginal) cannot occur. -/
lemma klCell_expand (a : A) (b : B) :
    klCell p target prediction a b =
      jointProb p target prediction a b * Real.log (jointProb p target prediction a b) -
      jointProb p target prediction a b * Real.log (outputProb p target a) -
      jointProb p target prediction a b * Real.log (outputProb p prediction b) := by
  by_cases hjoint : jointProb p target prediction a b = 0
  · unfold klCell
    rw [hjoint]
    simp
  · have hpos : 0 < jointProb p target prediction a b :=
      (jointProb_nonneg p target prediction a b).lt_of_ne (Ne.symm hjoint)
    obtain ⟨htpos, hppos⟩ := jointProb_pos_imp p target prediction hpos
    unfold klCell
    rw [Real.log_div (ne_of_gt hpos)
        (mul_ne_zero (ne_of_gt htpos) (ne_of_gt hppos)),
      Real.log_mul (ne_of_gt htpos) (ne_of_gt hppos)]
    ring

/-- The joint `x log x` sum is the negative joint expected surprisal. -/
lemma sum_joint_log_joint :
    ∑ a, ∑ b, jointProb p target prediction a b * Real.log (jointProb p target prediction a b) =
      -expectedSurprisal p (fun ω => (target ω, prediction ω)) := by
  have h := sum_outputProb_mul_log p (fun ω => (target ω, prediction ω))
  rw [Fintype.sum_prod_type] at h
  simpa [jointProb] using h

/-- The target-marginal `x log x` sum, weighted by the joint distribution, is
the negative target expected surprisal. -/
lemma sum_joint_log_target :
    ∑ a, ∑ b, jointProb p target prediction a b * Real.log (outputProb p target a) =
      -expectedSurprisal p target := by
  calc
    ∑ a, ∑ b, jointProb p target prediction a b * Real.log (outputProb p target a) =
        ∑ a, outputProb p target a * Real.log (outputProb p target a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, sum_jointProb_target p target prediction a]
    _ = -expectedSurprisal p target := sum_outputProb_mul_log p target

/-- The prediction-marginal `x log x` sum, weighted by the joint distribution,
is the negative prediction expected surprisal. -/
lemma sum_joint_log_prediction :
    ∑ a, ∑ b, jointProb p target prediction a b * Real.log (outputProb p prediction b) =
      -expectedSurprisal p prediction := by
  calc
    ∑ a, ∑ b, jointProb p target prediction a b * Real.log (outputProb p prediction b) =
        ∑ b, ∑ a, jointProb p target prediction a b * Real.log (outputProb p prediction b) :=
      Finset.sum_comm
    _ = ∑ b, outputProb p prediction b * Real.log (outputProb p prediction b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul, sum_jointProb_prediction p target prediction b]
    _ = -expectedSurprisal p prediction := sum_outputProb_mul_log p prediction

/-- **Mutual information is the finite KL divergence** of the joint output
distribution from the product of its marginals:

`I(target; prediction) = ∑ a ∑ b, q(a,b) * log (q(a,b) / (qT(a) * qP(b)))`. -/
lemma mutualInformation_eq_klSum :
    mutualInformation p target prediction = ∑ a, ∑ b, klCell p target prediction a b := by
  simp_rw [klCell_expand p target prediction, Finset.sum_sub_distrib]
  rw [sum_joint_log_joint p target prediction, sum_joint_log_target p target prediction,
    sum_joint_log_prediction p target prediction]
  unfold mutualInformation
  ring

/-- **Nonnegativity of mutual information** on finite task spaces:
`0 ≤ I(target; prediction)`. -/
lemma mutualInformation_nonneg : 0 ≤ mutualInformation p target prediction := by
  rw [mutualInformation_eq_klSum p target prediction]
  have h := log_sum_nonneg (fun x : A × B => jointProb p target prediction x.1 x.2)
    (fun x : A × B => outputProb p target x.1 * outputProb p prediction x.2)
    (fun x => jointProb_nonneg p target prediction x.1 x.2)
    (fun x => mul_nonneg (outputProb_nonneg p target x.1) (outputProb_nonneg p prediction x.2))
    (fun x hx => by
      obtain ⟨ht, hp⟩ := jointProb_pos_imp p target prediction hx
      exact mul_pos ht hp)
    (by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [sum_jointProb p target prediction, sum_marginals_mul p target prediction])
  rw [Fintype.sum_prod_type] at h
  simpa [klCell] using h

/-- **Symmetry of mutual information**: `I(target; prediction) = I(prediction; target)`.
The joint expected surprisal is invariant under swapping the pair because
`Prod.swap` is an injective recoding. -/
lemma mutualInformation_symm :
    mutualInformation p target prediction = mutualInformation p prediction target := by
  unfold mutualInformation
  have hpair : expectedSurprisal p (fun ω => (prediction ω, target ω)) =
      expectedSurprisal p (fun ω => (target ω, prediction ω)) := by
    have h := expectedSurprisal_comp_injective p (fun ω => (target ω, prediction ω))
      Prod.swap Prod.swap_injective
    have heq : Prod.swap ∘ (fun ω => (target ω, prediction ω)) =
        (fun ω => (prediction ω, target ω)) := by
      funext ω
      rfl
    rw [heq] at h
    exact h
  rw [hpair]
  ring

end MutualInformationKL

/-! ## General deterministic data processing (post-processing the prediction) -/

/-- Post-processing cannot decrease any output fiber: the fiber of `prediction`
at `b` is contained in the fiber of `g ∘ prediction` at `g b`. -/
lemma outputProb_le_outputProb_postprocess {B C : Type*}
    (p : PMF Ω) (prediction : Ω → B) (g : B → C) (b : B) :
    outputProb p prediction b ≤ outputProb p (g ∘ prediction) (g b) := by
  rw [outputProb_eq_sum_filter, outputProb_eq_sum_filter]
  simp only [Function.comp_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rw [hω]
  · intro ω _ _
    exact prob_nonneg p ω

section PostprocessingDPI

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  (p : PMF Ω) (target : Ω → A) (prediction : Ω → B) (g : B → C)

omit [Fintype A] [Fintype B] [Fintype C] in
/-- Post-processing cannot decrease any joint fiber: the joint fiber of
`(target, prediction)` at `(a, b)` is contained in the joint fiber of
`(target, g ∘ prediction)` at `(a, g b)`. -/
lemma jointProb_le_jointProb_postprocess (a : A) (b : B) :
    jointProb p target prediction a b ≤ jointProb p target (g ∘ prediction) a (g b) := by
  unfold jointProb
  simp only [Function.comp_apply]
  rw [outputProb_eq_sum_filter, outputProb_eq_sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact congrArg (fun x : A × B => (x.1, g x.2)) hω
  · intro ω _ _
    exact prob_nonneg p ω

/-- The KL cell of the processed prediction `g ∘ prediction`, regrouped onto
the original joint cell `(a, b)`: the contribution of cell `(a, b)` to
`I(target; g ∘ prediction)` after grouping joint cells by processed value
(`sum_jointProb_postprocess_grouping`). -/
noncomputable def klCellPostprocess (a : A) (b : B) : ℝ :=
  jointProb p target prediction a b *
    Real.log (jointProb p target (g ∘ prediction) a (g b) /
      (outputProb p target a * outputProb p (g ∘ prediction) (g b)))

/-- The comparison distribution on original joint cells used in the
post-processing DPI: `r(a, b) = qP(b) * q'(a, g b) / qC(g b)`, where `q'` is
the processed joint distribution and `qC` the processed prediction marginal.
Its total is one (`sum_postprocessRatio`) and its support contains the joint
support (`postprocessRatio_pos`), so `log_sum_nonneg` applies to it. -/
noncomputable def postprocessRatio (a : A) (b : B) : ℝ :=
  outputProb p prediction b * jointProb p target (g ∘ prediction) a (g b) /
    outputProb p (g ∘ prediction) (g b)

/-- **Grouping joint cells by processed value.** For any `h : A → C → ℝ`,
summing the processed joint distribution against `h` equals summing the
original joint distribution against `h` composed with `g` on the second
coordinate.  Both sides equal `∑ ω, prob p ω * h (target ω) (g (prediction ω))`
by the expected-value lemma `sum_outputProb_mul` applied to the pair
observables. -/
lemma sum_jointProb_postprocess_grouping (h : A → C → ℝ) :
    ∑ a, ∑ c, jointProb p target (g ∘ prediction) a c * h a c =
    ∑ a, ∑ b, jointProb p target prediction a b * h a (g b) := by
  unfold jointProb
  simp only [Function.comp_apply]
  rw [← Fintype.sum_prod_type (f := fun j : A × C =>
    outputProb p (fun ω => (target ω, g (prediction ω))) j * h j.1 j.2)]
  rw [← Fintype.sum_prod_type (f := fun j : A × B =>
    outputProb p (fun ω => (target ω, prediction ω)) j * h j.1 (g j.2))]
  rw [sum_outputProb_mul p (fun ω => (target ω, g (prediction ω)))
    (fun j : A × C => h j.1 j.2)]
  rw [sum_outputProb_mul p (fun ω => (target ω, prediction ω))
    (fun j : A × B => h j.1 (g j.2))]

/-- Log-algebra identity behind the post-processing DPI cell difference: for
positive `q qT qP q' qC`,
`q log(q/(qT·qP)) - q log(q'/(qT·qC)) = q log(q/(qP·q'/qC))`. -/
lemma mul_log_div_sub_mul_log_div_eq {q qT qP q' qC : ℝ}
    (hq : 0 < q) (hqT : 0 < qT) (hqP : 0 < qP) (hq' : 0 < q') (hqC : 0 < qC) :
    q * Real.log (q / (qT * qP)) - q * Real.log (q' / (qT * qC)) =
    q * Real.log (q / (qP * q' / qC)) := by
  rw [Real.log_div (ne_of_gt hq) (mul_ne_zero (ne_of_gt hqT) (ne_of_gt hqP)),
    Real.log_mul (ne_of_gt hqT) (ne_of_gt hqP),
    Real.log_div (ne_of_gt hq') (mul_ne_zero (ne_of_gt hqT) (ne_of_gt hqC)),
    Real.log_mul (ne_of_gt hqT) (ne_of_gt hqC),
    Real.log_div (ne_of_gt hq)
      (div_ne_zero (mul_ne_zero (ne_of_gt hqP) (ne_of_gt hq')) (ne_of_gt hqC)),
    Real.log_div (mul_ne_zero (ne_of_gt hqP) (ne_of_gt hq')) (ne_of_gt hqC),
    Real.log_mul (ne_of_gt hqP) (ne_of_gt hq')]
  ring

omit [Fintype A] [Fintype B] [Fintype C] in
lemma postprocessRatio_nonneg (a : A) (b : B) : 0 ≤ postprocessRatio p target prediction g a b := by
  unfold postprocessRatio
  exact div_nonneg (mul_nonneg (outputProb_nonneg _ _ _) (jointProb_nonneg _ _ _ _ _))
    (outputProb_nonneg _ _ _)

omit [Fintype A] [Fintype B] [Fintype C] in
/-- The support condition for the post-processing DPI: a positive joint cell
has positive `postprocessRatio`, because post-processing cannot decrease the
prediction marginal or the joint fiber (`outputProb_le_outputProb_postprocess`,
`jointProb_le_jointProb_postprocess`). -/
lemma postprocessRatio_pos {a : A} {b : B} (h : 0 < jointProb p target prediction a b) :
    0 < postprocessRatio p target prediction g a b := by
  obtain ⟨htpos, hppos⟩ := jointProb_pos_imp p target prediction h
  have hq'pos : 0 < jointProb p target (g ∘ prediction) a (g b) :=
    lt_of_lt_of_le h (jointProb_le_jointProb_postprocess p target prediction g a b)
  have hqCpos : 0 < outputProb p (g ∘ prediction) (g b) :=
    lt_of_lt_of_le hppos (outputProb_le_outputProb_postprocess p prediction g b)
  unfold postprocessRatio
  exact div_pos (mul_pos hppos hq'pos) hqCpos

omit [Fintype C] in
/-- The comparison distribution `postprocessRatio` has total one, so
`log_sum_nonneg` applies to the joint distribution against it.  Zero cells are
handled explicitly: where the processed marginal `qC(g b)` vanishes, the
prediction marginal `qP(b)` vanishes too and the cell contributes `0`. -/
lemma sum_postprocessRatio : ∑ a, ∑ b, postprocessRatio p target prediction g a b = 1 := by
  calc
    ∑ a, ∑ b, postprocessRatio p target prediction g a b =
        ∑ b, ∑ a, postprocessRatio p target prediction g a b := Finset.sum_comm
    _ = ∑ b, ((∑ a, outputProb p prediction b * jointProb p target (g ∘ prediction) a (g b)) /
        outputProb p (g ∘ prediction) (g b)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold postprocessRatio
      rw [← Finset.sum_div]
    _ = ∑ b, ((outputProb p prediction b *
        (∑ a, jointProb p target (g ∘ prediction) a (g b))) /
        outputProb p (g ∘ prediction) (g b)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
    _ = ∑ b, ((outputProb p prediction b * outputProb p (g ∘ prediction) (g b)) /
        outputProb p (g ∘ prediction) (g b)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [sum_jointProb_prediction p target (g ∘ prediction) (g b)]
    _ = ∑ b, outputProb p prediction b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : outputProb p (g ∘ prediction) (g b) = 0
      · have hqP : outputProb p prediction b = 0 :=
          le_antisymm (h ▸ outputProb_le_outputProb_postprocess p prediction g b)
            (outputProb_nonneg p prediction b)
        simp [h, hqP]
      · rw [mul_div_cancel_right₀ _ h]
    _ = 1 := sum_outputProb p prediction

omit [Fintype A] [Fintype B] [Fintype C] in
/-- Cell-wise difference between the original KL cell and the regrouped
processed KL cell: it equals the original joint mass times the log-ratio
against `postprocessRatio`.  Zero joint cells contribute zero on both sides
(mathlib's `Real.log 0 = 0` convention); positive cells use
`mul_log_div_sub_mul_log_div_eq` with the positivity supplied by
`jointProb_pos_imp`, `jointProb_le_jointProb_postprocess`, and
`outputProb_le_outputProb_postprocess`. -/
lemma klCell_sub_klCellPostprocess (a : A) (b : B) :
    klCell p target prediction a b - klCellPostprocess p target prediction g a b =
    jointProb p target prediction a b *
      Real.log (jointProb p target prediction a b /
        postprocessRatio p target prediction g a b) := by
  by_cases hjoint : jointProb p target prediction a b = 0
  · simp [klCell, klCellPostprocess, postprocessRatio, hjoint]
  · have hpos : 0 < jointProb p target prediction a b :=
      (jointProb_nonneg p target prediction a b).lt_of_ne (Ne.symm hjoint)
    obtain ⟨htpos, hppos⟩ := jointProb_pos_imp p target prediction hpos
    have hq'pos : 0 < jointProb p target (g ∘ prediction) a (g b) :=
      lt_of_lt_of_le hpos (jointProb_le_jointProb_postprocess p target prediction g a b)
    have hqCpos : 0 < outputProb p (g ∘ prediction) (g b) :=
      lt_of_lt_of_le hppos (outputProb_le_outputProb_postprocess p prediction g b)
    unfold klCell klCellPostprocess postprocessRatio
    exact mul_log_div_sub_mul_log_div_eq hpos htpos hppos hq'pos hqCpos

/-- **General deterministic data-processing inequality (DPI).** Post-processing
an arbitrary prediction cannot increase mutual information about the target:

`I(target; g ∘ prediction) ≤ I(target; prediction)` for any `g : B → C`.

Proof: write both sides as finite KL sums (`mutualInformation_eq_klSum`),
regroup the processed sum onto the original joint cells
(`sum_jointProb_postprocess_grouping`), and note the cell-wise difference is
`q(a,b) log(q(a,b) / r(a,b))` with `r = postprocessRatio` (`klCell_sub_klCellPostprocess`).
Since `r` is nonnegative, has total one (`sum_postprocessRatio`), and its
support contains the joint support (`postprocessRatio_pos`), the finite
log-sum inequality `log_sum_nonneg` makes the difference nonnegative.
Zero-probability cells contribute zero throughout. -/
lemma mutualInformation_postprocess_le :
    mutualInformation p target (g ∘ prediction) ≤ mutualInformation p target prediction := by
  have hMI_proc : mutualInformation p target (g ∘ prediction) =
      ∑ a, ∑ b, klCellPostprocess p target prediction g a b := by
    rw [mutualInformation_eq_klSum p target (g ∘ prediction)]
    unfold klCell klCellPostprocess
    exact sum_jointProb_postprocess_grouping p target prediction g
      (fun a c => Real.log (jointProb p target (g ∘ prediction) a c /
        (outputProb p target a * outputProb p (g ∘ prediction) c)))
  rw [hMI_proc, mutualInformation_eq_klSum p target prediction]
  have hdiff : (∑ a, ∑ b, klCell p target prediction a b) -
      (∑ a, ∑ b, klCellPostprocess p target prediction g a b) =
      ∑ a, ∑ b, (klCell p target prediction a b - klCellPostprocess p target prediction g a b) := by
    simp_rw [← Finset.sum_sub_distrib]
  have hnonneg : 0 ≤ (∑ a, ∑ b, klCell p target prediction a b) -
      (∑ a, ∑ b, klCellPostprocess p target prediction g a b) := by
    rw [hdiff]
    simp_rw [klCell_sub_klCellPostprocess p target prediction g]
    have hkl : 0 ≤ ∑ x : A × B, jointProb p target prediction x.1 x.2 *
        Real.log (jointProb p target prediction x.1 x.2 /
          postprocessRatio p target prediction g x.1 x.2) :=
      log_sum_nonneg (fun x : A × B => jointProb p target prediction x.1 x.2)
        (fun x : A × B => postprocessRatio p target prediction g x.1 x.2)
        (fun x => jointProb_nonneg p target prediction x.1 x.2)
        (fun x => postprocessRatio_nonneg p target prediction g x.1 x.2)
        (fun x hx => postprocessRatio_pos p target prediction g hx)
        (by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [sum_jointProb p target prediction, sum_postprocessRatio p target prediction g])
    rw [Fintype.sum_prod_type] at hkl
    simpa using hkl
  linarith

end PostprocessingDPI

/-! ## Refinement without positivity hypotheses, and target recodings (narrow scope) -/

/-- Refinement increases expected revealed information.

This strengthens `expectedSurprisal_le_expectedSurprisal_of_refines` by
dropping its positivity hypothesis: at any `x` where the finer fiber has zero
output probability, `prob p x = 0` as well (the point lies in its own fiber),
so the term contributes `0` to both sides and the pointwise surprisal
comparison is vacuous there. -/
lemma expectedSurprisal_le_expectedSurprisal_of_refines' {A B : Type*}
    (p : PMF Ω) {f : Ω → A} {g : Ω → B} (h : Refines f g) :
    expectedSurprisal p g ≤ expectedSurprisal p f := by
  obtain ⟨k, rfl⟩ := h
  unfold expectedSurprisal
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : prob p x = 0
  · simp [hx]
  · have hxpos : 0 < prob p x := (prob_nonneg p x).lt_of_ne (Ne.symm hx)
    have hfpos : 0 < outputProb p f (f x) := outputProb_pos_of_prob_pos p f x hxpos
    exact mul_le_mul_of_nonneg_left
      (surprisal_le_surprisal_of_refines (f := f) (g := k ∘ f) p ⟨k, rfl⟩ x hfpos)
      (prob_nonneg p x)

/-- Mutual information between the target and a deterministic recoding
`g ∘ target` **of the target** equals the recoded observable's expected
surprisal.

Scope: this concerns recodings of the *target* only.  It is not the general
data-processing inequality for post-processing an arbitrary prediction; see
`mutualInformation_postprocess_le` for that. -/
lemma mutualInformation_targetRecoding_eq {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (target : Ω → A) (g : A → B) :
    mutualInformation p target (g ∘ target) = expectedSurprisal p (g ∘ target) := by
  unfold mutualInformation
  simp only [Function.comp_apply]
  rw [expectedSurprisal_pair_comp p target g]
  ring

/-- **Data processing for deterministic recodings of the target (narrow
scope).** A prediction that is a deterministic function `g ∘ target` *of the
target* delivers at most the target's own entropy:

`I(target; g ∘ target) ≤ I(target; target) = H(target)`.

Scope: the processed quantity is a recoding of the *target*, not an arbitrary
prediction, so this is not the general DPI.  The general deterministic DPI for
post-processing an arbitrary prediction is `mutualInformation_postprocess_le`. -/
lemma mutualInformation_targetRecoding_le {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (target : Ω → A) (g : A → B) :
    mutualInformation p target (g ∘ target) ≤ mutualInformation p target target := by
  rw [mutualInformation_targetRecoding_eq p target g, mutualInformation_perfect p target]
  exact expectedSurprisal_le_expectedSurprisal_of_refines' p ⟨g, rfl⟩

/-- **Data processing for a deterministic chain of target recodings (narrow
scope).** If the prediction is the recoding `(h ∘ f) ∘ target` **of the target**
and the intermediate observable is `f ∘ target`, then
`I(target; (h ∘ f) ∘ target) ≤ I(target; f ∘ target)`.

Scope: both observables are recodings of the *target*; this is not the general
DPI for post-processing an arbitrary prediction (see
`mutualInformation_postprocess_le`). -/
lemma mutualInformation_targetRecoding_chain_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (target : Ω → A) (f : A → B) (h : B → C) :
    mutualInformation p target ((h ∘ f) ∘ target) ≤ mutualInformation p target (f ∘ target) := by
  rw [mutualInformation_targetRecoding_eq p target (h ∘ f),
    mutualInformation_targetRecoding_eq p target f]
  exact expectedSurprisal_le_expectedSurprisal_of_refines' p ⟨h, rfl⟩

/-- Mutual information is bounded above by the target's expected surprisal:
`I(target; prediction) ≤ H(target)`.  The pair observable refines the
prediction, so `H(prediction) ≤ H(target, prediction)`. -/
lemma mutualInformation_le_expectedSurprisal_target {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (target : Ω → A) (prediction : Ω → B) :
    mutualInformation p target prediction ≤ expectedSurprisal p target := by
  unfold mutualInformation
  have hle := expectedSurprisal_le_expectedSurprisal_of_refines' p
    (show Refines (fun ω => (target ω, prediction ω)) prediction from ⟨Prod.snd, rfl⟩)
  linarith

/-- Mutual information is bounded above by the prediction's expected surprisal:
`I(target; prediction) ≤ H(prediction)`. -/
lemma mutualInformation_le_expectedSurprisal_prediction {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF Ω) (target : Ω → A) (prediction : Ω → B) :
    mutualInformation p target prediction ≤ expectedSurprisal p prediction := by
  rw [mutualInformation_symm p target prediction]
  exact mutualInformation_le_expectedSurprisal_target p prediction target

end EntropyAI
