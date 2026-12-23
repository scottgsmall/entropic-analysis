/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/
import Mathlib.Tactic.NormNum
import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicSetLikeDefs

/-!
# Holarchic Measure Theory: Definitions

Definitions pertaining to σ-algebras in measurable spaces.
-/

set_option linter.style.emptyLine false

namespace HolarchicMeasureTheory

namespace Defs

open MeasureTheory
open HolarchicSetLike.Defs


/-- Definitions pertaining to σ-algebras in measurable spaces. -/

def countableOrCocountable (s : Set α) : Prop := s.Countable ∨ sᶜ.Countable

def containsEmptySet (C : Set (Set α)) : Prop := ∅ ∈ C

def closedUnderComplement (C : Set (Set α)) : Prop := ∀ s ∈ C, sᶜ ∈ C

def closedUnderCountableUnion (C : Set (Set α)) : Prop := ∀ D ⊆ C, D.Countable → ⋃₀ D ∈ C

def isSigmaAlgebra (C : Set (Set α)) : Prop :=
  containsEmptySet C ∧ closedUnderComplement C ∧ closedUnderCountableUnion C

/-- Extracts the σ-algebra from a specified measurable space `m`. -/
def sigmaAlgebraOf (m : MeasurableSpace α) : Set (Set α) := {s | MeasurableSet[m] s}

/-- Constructs the minimal measurable space from `C` and returns its σ-algebra. -/
def minimalSigmaAlgebraContaining (C : Set (Set α)) : Set (Set α) :=
  sigmaAlgebraOf (MeasurableSpace.generateFrom C)




end Defs


namespace Test

open MeasureTheory
open HolarchicSetLike.Defs
open HolarchicMeasureTheory.Defs

/-- Test general definitions pertaining to σ-algebras in measurable spaces. -/

example (C : Set (Set α)) : s ∈ C → MeasurableSet[MeasurableSpace.generateFrom C] s := by
  exact MeasurableSpace.measurableSet_generateFrom

example (C : Set (Set α)) : s ∈ C → s ∈ minimalSigmaAlgebraContaining C  := by
  unfold minimalSigmaAlgebraContaining sigmaAlgebraOf
  exact MeasurableSpace.measurableSet_generateFrom

/-- Test specific examples. -/

example : ({2} : Finset (Fin 4)) ∉ ({{0}, {1}, {0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := by
  decide

set_option linter.flexible false in -- don't warn about use of simp [Set.ext_iff]
example : ({2} : Set (Fin 4)) ∉ ({{0}, {1}, {0, 1}, {2, 3}} : Set (Set (Fin 4))) := by
  simp [Set.ext_iff]
  decide



end Test

end HolarchicMeasureTheory
