/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/
import HolarchicAnalysis.ComplexEntropyDefs
import HolarchicAnalysis.EntropyTheory


/-! Theory of the complex-valued entropy representation: magnitude = total
entropy, phase = intropy/extropy split; arithmetic on the entropy circles;
holomorphy of the phase flow -/

set_option linter.style.emptyLine false

namespace Entropy

open MeasureTheory
open HolarchicSetLike.Defs
open HolarchicMeasureTheory.Defs
open Set
open ENNReal

namespace ComplexTheory

open Defs
open ComplexDefs
open Theory

lemma entropy_nonneg {α : Type*} (m : MeasurableSpace α) (x : α) (μ : Measure α)
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) : 0 ≤ entropy m x μ := by
  unfold entropy
  have h1 : 0 < μ univ := μ.measure_univ_pos.2 hμ
  have h2 : μ (equivalenceClass (sigmaAlgebraOf m) x) ≤ μ univ := measure_mono (subset_univ _)
  have h4 : (1 : ℝ≥0∞) ≤ μ univ / μ (equivalenceClass (sigmaAlgebraOf m) x) := by
    by_cases h3 : μ (equivalenceClass (sigmaAlgebraOf m) x) = 0
    · rw [h3, ENNReal.div_zero h1.ne']
      exact le_top
    · have hfT : μ (equivalenceClass (sigmaAlgebraOf m) x) ≠ ∞ :=
        (h2.trans_lt (measure_lt_top μ univ)).ne
      rw [div_eq_mul_inv]
      calc (1 : ℝ≥0∞)
          = μ (equivalenceClass (sigmaAlgebraOf m) x) *
              (μ (equivalenceClass (sigmaAlgebraOf m) x))⁻¹ :=
            (ENNReal.mul_inv_cancel h3 hfT).symm
        _ ≤ μ univ * (μ (equivalenceClass (sigmaAlgebraOf m) x))⁻¹ := mul_le_mul_left h2 _
  rw [← log_one]
  exact log_le_log_iff.2 h4

lemma intropy_le_entropy {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β)
    (μ : Measure α) [IsFiniteMeasure μ] :
    intropy m x f μ ≤ entropy m x μ := by
  unfold intropy entropy
  refine log_le_log ?_
  have h2 : μ (functionalEquivalenceClass x f) ≤ μ univ := measure_mono (subset_univ _)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left h2 _

private lemma measure_fclass_ne_top {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β)
    (μ : Measure α) [IsFiniteMeasure μ] :
    μ (functionalEquivalenceClass x f) ≠ ∞ :=
  (measure_mono (subset_univ _) |>.trans_lt (measure_lt_top μ univ)).ne

private lemma measure_sigmaClass_ne_top {α : Type*} (m : MeasurableSpace α) (x : α)
    (μ : Measure α) [IsFiniteMeasure μ] :
    μ (equivalenceClass (sigmaAlgebraOf m) x) ≠ ∞ :=
  (measure_mono (subset_univ _) |>.trans_lt (measure_lt_top μ univ)).ne

private lemma univ_ne_zero {α : Type*} (m : MeasurableSpace α) (μ : Measure α)
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    μ univ ≠ 0 :=
  (μ.measure_univ_pos.2 hμ).ne'

/-- Under mild non-degeneracy hypotheses the entropy, intropy, and extropy are
real (neither `⊥` nor `⊤`) and equal to the coercion of an ordinary real log. -/
lemma entropy_eq_log {α : Type*} (m : MeasurableSpace α) (x : α) (μ : Measure α)
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hσ : μ (equivalenceClass (sigmaAlgebraOf m) x) ≠ 0) :
    entropy m x μ =
      (Real.log ((μ univ / μ (equivalenceClass (sigmaAlgebraOf m) x)).toReal) : EReal) := by
  unfold entropy
  apply ENNReal.log_pos_real
  · intro h
    rw [ENNReal.div_eq_zero_iff] at h
    rcases h with h | h
    · exact univ_ne_zero m μ hμ h
    · exact measure_sigmaClass_ne_top m x μ h
  · exact ENNReal.div_ne_top (measure_lt_top μ univ).ne hσ

lemma intropy_eq_log {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β) (μ : Measure α)
    [IsFiniteMeasure μ] (hf : μ (f ⁻¹' {f x}) ≠ 0)
    (hσ : μ (equivalenceClass (sigmaAlgebraOf m) x) ≠ 0) :
    intropy m x f μ =
      (Real.log ((μ (functionalEquivalenceClass x f) /
        μ (equivalenceClass (sigmaAlgebraOf m) x)).toReal) : EReal) := by
  unfold intropy
  apply ENNReal.log_pos_real
  · intro h
    rw [ENNReal.div_eq_zero_iff] at h
    rcases h with h | h
    · exact hf h
    · exact measure_sigmaClass_ne_top m x μ h
  · exact ENNReal.div_ne_top (measure_fclass_ne_top m x f μ) hσ

lemma extropy_eq_log {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β) (μ : Measure α)
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hf : μ (f ⁻¹' {f x}) ≠ 0) :
    extropy m x f μ =
      (Real.log ((μ univ / μ (functionalEquivalenceClass x f)).toReal) : EReal) := by
  unfold extropy
  apply ENNReal.log_pos_real
  · intro h
    rw [ENNReal.div_eq_zero_iff] at h
    rcases h with h | h
    · exact univ_ne_zero m μ hμ h
    · exact measure_fclass_ne_top m x f μ h
  · exact ENNReal.div_ne_top (measure_lt_top μ univ).ne hf

/-- Magnitude of the complex entropy equals the total entropy. -/
lemma norm_complexEntropy {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β)
    (μ : Measure α) [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    ‖complexEntropy m x f μ‖ = (entropy m x μ).toReal := by
  have hH : 0 ≤ entropy m x μ := entropy_nonneg m x μ hμ
  have hHr : 0 ≤ (entropy m x μ).toReal := EReal.toReal_nonneg hH
  rw [complexEntropy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hHr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The phase lies in `[0, π/2]`: `0` corresponds to pure extropy and `π/2` to
pure intropy. -/
lemma entropyPhase_nonneg {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β)
    (μ : Measure α) [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hI : 0 ≤ intropy m x f μ) :
    0 ≤ entropyPhase m x f μ := by
  have hHr : 0 ≤ (entropy m x μ).toReal := EReal.toReal_nonneg (entropy_nonneg m x μ hμ)
  unfold entropyPhase
  split_ifs with hH0
  · exact le_refl _
  · have hHr_pos : 0 < (entropy m x μ).toReal := lt_of_le_of_ne hHr (Ne.symm hH0)
    have hIr : 0 ≤ (intropy m x f μ).toReal := EReal.toReal_nonneg hI
    have hπ : 0 < Real.pi := Real.pi_pos
    positivity

lemma entropyPhase_le_pi_div_two {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β)
    (μ : Measure α) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (hσ : μ (equivalenceClass (sigmaAlgebraOf m) x) ≠ 0) (hI : 0 ≤ intropy m x f μ) :
    entropyPhase m x f μ ≤ Real.pi / 2 := by
  have hH : 0 ≤ entropy m x μ := entropy_nonneg m x μ hμ
  have hIH : intropy m x f μ ≤ entropy m x μ := intropy_le_entropy m x f μ
  have hIbot : intropy m x f μ ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le hI).ne'
  have hEtop : entropy m x μ ≠ ⊤ := by
    rw [entropy_eq_log m x μ hμ hσ]
    exact EReal.coe_ne_top _
  have hle : (intropy m x f μ).toReal ≤ (entropy m x μ).toReal :=
    EReal.toReal_le_toReal hIH hIbot hEtop
  have hHr : 0 ≤ (entropy m x μ).toReal := EReal.toReal_nonneg hH
  unfold entropyPhase
  split_ifs with hH0
  · have hπ : 0 < Real.pi := Real.pi_pos
    linarith
  · have hHr_pos : 0 < (entropy m x μ).toReal := lt_of_le_of_ne hHr (Ne.symm hH0)
    have hdiv : (intropy m x f μ).toReal / (entropy m x μ).toReal ≤ 1 :=
      (div_le_one hHr_pos).2 hle
    have hπ : 0 ≤ Real.pi / 2 := by positivity
    calc (Real.pi / 2) * ((intropy m x f μ).toReal / (entropy m x μ).toReal)
        ≤ (Real.pi / 2) * 1 := mul_le_mul_of_nonneg_left hdiv hπ
      _ = Real.pi / 2 := mul_one _

/-- Conservation law in rectangular form: `Re z + Im z = H`, i.e.
extropy + intropy = total entropy. -/
lemma rectangularEntropy_re_add_im {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β)
    (μ : Measure α) [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hf : μ (f ⁻¹' {f x}) ≠ 0)
    (hσ : μ (equivalenceClass (sigmaAlgebraOf m) x) ≠ 0) :
    (rectangularEntropy m x f μ).re + (rectangularEntropy m x f μ).im =
      (entropy m x μ).toReal := by
  unfold rectangularEntropy
  rw [extropy_eq_log m x f μ hμ hf, intropy_eq_log m x f μ hf hσ, entropy_eq_log m x μ hμ hσ]
  simp only [EReal.toReal_coe, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_self,
    zero_mul, add_zero, zero_add, one_mul]
  have hcons := intropy_plus_extropy_equals_entropy m x f μ hf
  rw [intropy_eq_log m x f μ hf hσ, extropy_eq_log m x f μ hμ hf,
    entropy_eq_log m x μ hμ hσ] at hcons
  have htr := congrArg EReal.toReal hcons
  rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    (EReal.coe_ne_bot _)] at htr
  simp only [EReal.toReal_coe] at htr
  linarith

/-- Multiplication of polar forms: magnitudes multiply and phases add. -/
lemma polar_mul (r s θ φ : ℝ) :
    (r * Complex.exp (θ * Complex.I)) * (s * Complex.exp (φ * Complex.I)) =
      (r * s) * Complex.exp ((θ + φ) * Complex.I) := by
  have h : Complex.exp (θ * Complex.I) * Complex.exp (φ * Complex.I) =
      Complex.exp ((θ + φ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc (r * Complex.exp (θ * Complex.I)) * (s * Complex.exp (φ * Complex.I))
      = (r * s) * (Complex.exp (θ * Complex.I) * Complex.exp (φ * Complex.I)) := by ring
    _ = (r * s) * Complex.exp ((θ + φ) * Complex.I) := by rw [h]

/-- The entropy circles are closed under multiplication: the product of a point
on the circle of radius `H₁` and a point on the circle of radius `H₂` lies on
the circle of radius `H₁ * H₂`. -/
lemma entropyCircle_mul {H₁ H₂ : ℝ} {z w : ℂ} (hz : z ∈ entropyCircle H₁)
    (hw : w ∈ entropyCircle H₂) :
    z * w ∈ entropyCircle (H₁ * H₂) := by
  simp only [entropyCircle, Set.mem_ofPred_eq] at hz hw ⊢
  rw [norm_mul, hz, hw]

/-- Addition: the triangle inequality. Equality holds iff the phases coincide
(the two measurement perspectives are aligned). -/
lemma entropyCircle_add_norm_le {H₁ H₂ : ℝ} {z w : ℂ} (hz : z ∈ entropyCircle H₁)
    (hw : w ∈ entropyCircle H₂) :
    ‖z + w‖ ≤ H₁ + H₂ := by
  simp only [entropyCircle, Set.mem_ofPred_eq] at hz hw
  calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
    _ = H₁ + H₂ := by rw [hz, hw]

/-- The phase flow `z ↦ exp(z·i)` is holomorphic on all of `ℂ`. -/
lemma differentiable_phaseFlow :
    Differentiable ℂ fun z : ℂ => Complex.exp (z * Complex.I) :=
  (Complex.differentiable_exp (𝕜 := ℂ)).comp
    (differentiable_id.mul (differentiable_const Complex.I))

/-- Derivative of the phase flow: `(d/dz) exp(z·i) = i · exp(z·i)` — the
Cauchy–Riemann equations in action. -/
lemma hasDerivAt_phaseFlow (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp (w * Complex.I))
      (Complex.I * Complex.exp (z * Complex.I)) z := by
  have h1 : HasDerivAt (fun w : ℂ => w * Complex.I) Complex.I z := by
    simpa using (hasDerivAt_id z).mul_const Complex.I
  simpa [mul_comm] using h1.cexp

end ComplexTheory

namespace Test

open Defs
open ComplexDefs
open ComplexTheory

namespace ContinuousMinkowskiSpacetimeExample

open Entropy.Test.ContinuousMinkowskiSpacetimeExample

/-!
## Worked example: the complex entropy of the 1+1D "Minkowski" model

In the continuous Minkowski example of `EntropyTheory.lean` (four unit cells,
counting-type measure of total mass 4), for the time-slice observable `f`:

- entropy `H = log 4`, intropy `I_in = log 2`, extropy `I_ex = log 2`;
- phase `θ = (π/2) · (log 2 / log 4) = π/4`;
- complex entropy `z = (log 4) · e^{iπ/4}`;
- `‖z‖ = log 4 = H` and `Re z + Im z = log 2 + log 2 = log 4 = H`.

Changing the observable (`f_space`, `f_cell`, `f_const`) rotates the phase on the
same circle `‖z‖ = log 4` — the analogue of a Lorentz boost.
-/

private lemma hμ_ne : μ ≠ 0 := by
  intro h
  have huniv : μ Set.univ = (4 : ℝ≥0∞) := mu_univ
  rw [h] at huniv
  simp at huniv

private lemma hσ_ne : μ (equivalenceClass (sigmaAlgebraOf m) x) ≠ 0 := by
  rw [sigmaClass_eq, mu_Ico_01]
  simp

private lemma entropy_toReal : (entropy m x μ).toReal = Real.log 4 := by
  have hE : entropy m x μ = ENNReal.log ((4 : ℝ≥0∞) / (1 : ℝ≥0∞)) := by
    unfold entropy
    rw [mu_sigmaClass, mu_univ]
  rw [hE, ENNReal.log_pos_real (by simp) (by simp), EReal.toReal_coe]
  simp

private lemma intropy_toReal : (intropy m x f μ).toReal = Real.log 2 := by
  have hI : intropy m x f μ = ENNReal.log ((2 : ℝ≥0∞) / (1 : ℝ≥0∞)) := by
    unfold intropy
    rw [show functionalEquivalenceClass x f = f ⁻¹' {f x} from rfl, mu_preimage, mu_sigmaClass]
  rw [hI, ENNReal.log_pos_real (by simp) (by simp), EReal.toReal_coe]
  simp

private lemma phase_eq : entropyPhase m x f μ = Real.pi / 4 := by
  unfold entropyPhase
  rw [entropy_toReal, intropy_toReal]
  have hlog4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ) = (2:ℝ) ^ (2:ℕ) by norm_num, Real.log_pow]
    norm_num
  have hne : Real.log (4:ℝ) ≠ 0 := by
    rw [hlog4]
    exact mul_ne_zero (by norm_num) (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [ite_eq_right hne, hlog4]
  field_simp
  ring

/-- The phase is π/4: intropy and extropy split the total entropy evenly. -/
example : entropyPhase m x f μ = Real.pi / 4 := phase_eq

/-- Magnitude of the complex entropy equals the total entropy log 4. -/
example : ‖complexEntropy m x f μ‖ = Real.log 4 := by
  rw [norm_complexEntropy m x f μ hμ_ne, entropy_toReal]

/-- The complex entropy itself: z = (log 4) · e^{iπ/4}. -/
example : complexEntropy m x f μ = (Real.log 4) * Complex.exp ((Real.pi / 4) * Complex.I) := by
  rw [complexEntropy, entropy_toReal, phase_eq]
  push_cast
  ring

/-- Conservation in rectangular form: Re z + Im z = log 4. -/
example : (rectangularEntropy m x f μ).re + (rectangularEntropy m x f μ).im = Real.log 4 := by
  have hf : μ (f ⁻¹' {f x}) ≠ 0 := by
    rw [mu_preimage]
    simp
  rw [rectangularEntropy_re_add_im m x f μ hμ_ne hf hσ_ne, entropy_toReal]

/-- All four observables give points on the same entropy circle ‖z‖ = log 4: they differ only by
    phase (the intropy/extropy split). -/
example : sameEntropyClass (complexEntropy m x f μ) (complexEntropy m x f_const μ) := by
  unfold sameEntropyClass
  rw [norm_complexEntropy m x f μ hμ_ne, norm_complexEntropy m x f_const μ hμ_ne]

example : sameEntropyClass (complexEntropy m x f μ) (complexEntropy m x f_space μ) := by
  unfold sameEntropyClass
  rw [norm_complexEntropy m x f μ hμ_ne, norm_complexEntropy m x f_space μ hμ_ne]

end ContinuousMinkowskiSpacetimeExample

end Test

end Entropy
