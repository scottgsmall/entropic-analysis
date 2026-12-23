/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/
import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicSetDefs
import HolarchicAnalysis.HolarchicSetTheory
import HolarchicAnalysis.HolarchicMeasureTheory


/-!
# Measure-Theoretic Entropy: Definitions

Definitions of entropy, intropy, and extropy in a measure-theoretic framework.
-/

set_option linter.style.emptyLine false


namespace Entropy

open MeasureTheory
open HolarchicSetLike.Defs
open HolarchicMeasureTheory.Defs
open Set
open ENNReal


namespace Defs

/-- The equivalence class of `x` under collection `C`: all `y` that belong to
exactly the same members of `C` as `x`. -/
def equivalenceClass {α : Type*} (C : Set (Set α)) (x : α) : Set α :=
  {y | ∀ s ∈ C, x ∈ s ↔ y ∈ s}

/-- The functional equivalence class of `x` under `f`: the preimage of `{f x}`. -/
def functionalEquivalenceClass {α β : Type*} (x : α) (f : α → β) : Set α :=
  f ⁻¹' {f x}

/-- Elements `x` and `y` are distinguishable by observable `f` under measure `μ`
if the intersection of their functional equivalence classes has measure zero. -/
def distinguishableBy {α β : Type*} [MeasurableSpace α] (μ : Measure α) (x y : α) (f : α → β)
    [IsFiniteMeasure μ] : Prop :=
  μ (functionalEquivalenceClass x f ∩ functionalEquivalenceClass y f) = 0

/-- The extropy of `x` under observable `f`: `log(μ(univ) / μ(f⁻¹({f x})))`,
the information revealed by observing `f(x)`. -/
noncomputable def extropy {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β) (μ : Measure α)
    [IsFiniteMeasure μ] : EReal := log ((μ univ)/(μ (functionalEquivalenceClass x f)))

/-- The intropy of `x` under observable `f`: `log(μ(f⁻¹({f x})) / μ(equivalence class))`,
what remains unresolved inside the σ-algebra equivalence class of `x`. -/
noncomputable def intropy {α β : Type*} (m : MeasurableSpace α) (x : α) (f : α → β) (μ : Measure α)
    [IsFiniteMeasure μ] : EReal :=
  log (μ (functionalEquivalenceClass x f) / μ (equivalenceClass (sigmaAlgebraOf m) x))

/-- The total entropy of `x`: `log(μ(univ) / μ(equivalence class))`,
the total information content at point `x`. -/
noncomputable def entropy {α : Type*} (m : MeasurableSpace α) (x : α) (μ : Measure α)
    [IsFiniteMeasure μ] : EReal := log ((μ univ)/(μ (equivalenceClass (sigmaAlgebraOf m) x)))

end Defs


namespace Test

end Test


end Entropy
