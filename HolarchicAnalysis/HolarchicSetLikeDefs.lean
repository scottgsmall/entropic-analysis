/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.Basic
import HolarchicAnalysis.SetUtility

/-!
# Holarchic Set-Like Structures: Definitions

Lean's mathlib implements `Set`, `Finset`, and `HashSet` separately, not
as a class hierarchy. In Mathlib, `SetLike` is a typeclass that acts
as an interface for all of those "set-like" objects.

The `HolarchicSetLike` namespace contains definitions and theorems
that use the `FilterableSetLike` interface, along with conversion
helpers to allow Lean to automatically coerce `Set`, `Finset`, and
`HashSet` to `FilterableSetLike`.
-/


set_option linter.style.emptyLine false

namespace HolarchicSetLike

open SetLike

namespace Defs


/-- A set-like collection that can be filtered by a predicate. -/
class FilterableSetLike (S : Type) (α : outParam Type) extends SetLike S α where
  filter : (α → Prop) → S → S

/-- Returns all members of filterable set-like collection `c` that contain element `x`. -/
def filterByElement {α : Type} {S : Type} {C : Type}
  [FilterableSetLike S α] [FilterableSetLike C S] (x : α) (c : C) : C :=
  FilterableSetLike.filter (fun s => x ∈ s : S → Prop) c

/-! ### Conversions to `FilterableSetLike` -/

/-- Converts a `Set α` to a `SetLike` instance using the identity function. -/
instance : SetLike (Set α) α where
  coe := id
  coe_injective := fun _s1 _s2 h => h

/-- Converts a `Set α` to a `FilterableSetLike` instance. -/
instance : FilterableSetLike (Set α) α where
  toSetLike := inferInstance
  filter p s := {x ∈ s | p x}

/-- Converts a `Finset α` to a `FilterableSetLike` instance.
Noncomputable because `p` is an arbitrary `Prop` predicate, so decidability is classical. -/
noncomputable instance : FilterableSetLike (Finset α) α where
  toSetLike := inferInstance
  filter p s := @Finset.filter α p (Classical.decPred p) s

/-! ### Indistinguishability and distinguishability

Given a collection `c` of sets of `α`, and elements `x` and `y` of `α`, we
examine whether it is possible to distinguish `x` from `y` in the context
of `c`. That is, we look for sets in `c` that contain exactly one of `x` or `y`.
If no such sets exist, then `x` and `y` are indistinguishable in the context of `c`.
-/

/-- Returns all elements of `α` that are in every member of `c` that includes `x`. -/
def indistinguishableClass {α : Type} {S : Type} {C : Type}
  [FilterableSetLike S α] [FilterableSetLike C S] (x : α) (c : C) : Set α :=
  {y : α | ∀ s ∈ filterByElement x c, y ∈ s}

/-- Element `y` is indistinguishable from element `x` in context `c` if
`y` is in every member of `c` that contains `x`. -/
def indistinguishableInContext {α : Type} {S : Type} {C : Type}
  [FilterableSetLike S α] [FilterableSetLike C S] [DecidableEq α] (x y : α)
    (c : C) : Prop :=
  y ∈ indistinguishableClass x c

/-- Elements `x` and `y` of `α` are distinguishable by sets `C` and `D` if each contains
exactly one of them: `x` in `C` and `y` in `D`, or vice versa.
Note that `C` and `D` need not be members of the same collection. -/
def distinguishableBy {α : Type} {S : Type}
  [SetLike S α] (x y : α) (C D : S) : Prop :=
  (x ∈ C ∧ x ∉ D ∧ y ∈ D ∧ y ∉ C) ∨ (x ∈ D ∧ x ∉ C ∧ y ∈ C ∧ y ∉ D)

/-- Elements `x` and `y` are distinguishable in the context of collection `c` if
they are distinguishable by some pair `X` and `Y` of sets in `c`. -/
def distinguishableInContext {α : Type} {S : Type} {C : Type}
  [SetLike S α] [SetLike C S] (x y : α) (c : C) : Prop :=
  ∃ X Y : S, X ∈ c ∧ Y ∈ c ∧ distinguishableBy x y X Y


/-- Conventional term characterizing how two sets can intersect. -/
def nested {α : Type} {S : Type} [SetLike S α] (s t : S) : Prop :=
  (SetLike.coe s ∩ SetLike.coe t = SetLike.coe s) ∨
  (SetLike.coe s ∩ SetLike.coe t = SetLike.coe t)

/-! ### Fluid-dynamic analogies -/

/-- Elements of a laminar (or "layer") collection `c` are fully ordered
by set containment. -/
def laminar {α : Type} {S : Type} {C : Type}
  [SetLike S α] [SetLike C S] (c : C) : Prop :=
  ∀ s ∈ c, ∀ t ∈ c, nested s t

/-- Elements of a multi-laminar (or "multi-layer") collection `c` are
partially ordered by set containment, a.k.a. parallel hierarchical containment. -/
def multiLaminar {α : Type} {S : Type} {C : Type}
  [SetLike S α] [SetLike C S] (c : C) : Prop :=
  ∀ s ∈ c, ∀ t ∈ c, nested s t ∨ Disjoint (s : Set α) (t : Set α)

/-- Elements of a turbulent collection `c` are not partially ordered by
set containment. -/
def turbulent {α : Type} {S : Type} {C : Type}
  [SetLike S α] [SetLike C S] (c : C) : Prop :=
  ¬ multiLaminar c

/-! ### Intersection classification -/

/-- Synonym for sets `s` and `t` being nested. -/
def whollyIntersect {α : Type} {S : Type} [SetLike S α] (s t : S) : Prop :=
  nested s t

/-- A specific kind of intersection that breaks multi-laminar
(parallel hierarchical) containment. -/
def partiallyIntersect {α : Type} {S : Type} [SetLike S α] (s t : S) : Prop :=
  ∃ x y z : α, (x ∈ s) ∧ (x ∉ t) ∧ (y ∈ t) ∧ (y ∉ s) ∧ (z ∈ s) ∧ (z ∈ t)

/-! ### Holarchicity -/

/-- Sets `s` and `t` intersect holonically if they intersect
wholly or are disjoint. -/
def holonicallyIntersect {α : Type} {S : Type} [SetLike S α] (s t : S) : Prop :=
  (whollyIntersect s t) ∨ Disjoint (s : Set α) (t : Set α)

/-- A set `h` is holonic in context `C` if `h` holonically intersects
every set `s` in `C`. Note: `h` need not be a member of `C`. -/
def holonicInContext {α : Type} {S : Type} [SetLike S α] (h : S) (C : Set S) : Prop :=
     ∀ s ∈ C, holonicallyIntersect h s

/-- A collection of sets `C` is holarchic if every element `c` in `C`
is holonic in `C`. -/
def holarchic {α : Type} {S : Type} [SetLike S α] (C : Set S) : Prop :=
     ∀ c ∈ C, holonicInContext c C


namespace Test

open HolarchicSetLike.Defs

example : ¬ (distinguishableBy (S := Set ℕ) 1 2 {1,2} {1,2,3}) := by
  unfold distinguishableBy
  simp

example : distinguishableBy (S := Set ℕ) 1 3 {1,2} {3,4} := by
  unfold distinguishableBy
  simp

example : whollyIntersect (S := Set ℕ) {1, 2} {2} := by
  unfold whollyIntersect nested
  simp

example : partiallyIntersect (S := Set ℕ) {1, 2} {2, 3} := by
  use 1, 3
  simp

example : holonicallyIntersect (S := Set ℕ) {1, 2, 3} {1, 3} := by
  unfold holonicallyIntersect whollyIntersect nested
  simp

example : holonicInContext (S := Set ℕ) {1, 3} {{1, 2, 3}, {1, 3}} := by
  unfold holonicInContext holonicallyIntersect whollyIntersect nested
  simp

example : holarchic (S := Set ℕ) {{1, 2, 3}, {1, 3}, {2}} := by
  unfold holarchic holonicInContext holonicallyIntersect whollyIntersect nested
  simp [Set.disjoint_iff, Set.eq_empty_iff_forall_notMem]

example : ⋂₀ ({A : Set ℕ | A ∈ ({({1, 2} : Set ℕ), {1, 2, 3}} : Set (Set ℕ))
        ∧ 1 ∈ A} : Set (Set ℕ)) = ({1, 2} : Set ℕ) := by
  grind

def A : Set ℕ := {1, 2}
def B : Set ℕ := {1, 2, 3}
def C : Set (Set ℕ) := {A, B}

example : ⋂₀ C = A := by
  classical
  ext n
  simp [C, A, B]
  grind

example : indistinguishableClass 1 C = A := by
  unfold indistinguishableClass filterByElement
  simp [C, A, B, FilterableSetLike.filter]
  grind


example : indistinguishableInContext 1 2 C := by
  unfold indistinguishableInContext indistinguishableClass filterByElement
  simp [C, A, B, FilterableSetLike.filter]


end Test

end Defs

end HolarchicSetLike
