/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/
import HolarchicAnalysis.EntropyDefs


/-!
# Complex Entropy: Definitions

Complex-valued representation of entropy: total entropy as magnitude,
intropy/extropy split as phase.
-/

set_option linter.style.emptyLine false

namespace Entropy

open MeasureTheory
open HolarchicSetLike.Defs
open HolarchicMeasureTheory.Defs
open Set

namespace ComplexDefs

open Defs

/-- Phase angle encoding the intropy/extropy split induced by the measurement
perspective `f`: `θ = (π/2) · I_in / H`. When the total entropy `H` is zero the
phase is defined to be `0`. -/
noncomputable def entropyPhase {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β)
    (μ : Measure α) [IsFiniteMeasure μ] : ℝ :=
  if (entropy m x μ).toReal = 0 then 0
  else (Real.pi / 2) * ((intropy m x f μ).toReal / (entropy m x μ).toReal)

/-- Complex entropy in polar form: the magnitude `‖z‖ = H` is the total entropy
and the phase `arg z = θ` is the intropy/extropy split induced by the observable
`f`. -/
noncomputable def complexEntropy {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β)
    (μ : Measure α) [IsFiniteMeasure μ] : ℂ :=
  (entropy m x μ).toReal * Complex.exp (entropyPhase m x f μ * Complex.I)

/-- Rectangular form of complex entropy: the real part is the extropy and the
imaginary part is the intropy, so `Re z + Im z = H` is the conservation law
`intropy + extropy = entropy`. -/
noncomputable def rectangularEntropy {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β)
    (μ : Measure α) [IsFiniteMeasure μ] : ℂ :=
  (extropy m x f μ).toReal + Complex.I * (intropy m x f μ).toReal

/-- Equivalence class of complex entropies with fixed magnitude (total entropy)
and varying phase (intropy/extropy split): the circle of radius `H` in `ℂ`. -/
def entropyCircle (H : ℝ) : Set ℂ := {z | ‖z‖ = H}

/-- Two complex entropies are equivalent iff they have the same total entropy
(magnitude); the phase (intropy/extropy split) is allowed to vary. -/
def sameEntropyClass (z w : ℂ) : Prop := ‖z‖ = ‖w‖

end ComplexDefs

end Entropy
