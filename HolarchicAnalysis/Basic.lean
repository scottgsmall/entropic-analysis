/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Setoid.Partition
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.OuterMeasure
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import HolarchicAnalysis.SetUtility

/-!
# Common Imports and Settings

Shared imports and linter settings for all Holarchic Analysis modules.
-/

set_option linter.style.emptyLine false
