/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Defs

/-! Utility functions for working with sets -/

set_option linter.style.emptyLine false

namespace SetUtility

namespace Defs

/-! Convenient notations -/

def isSingleton (α : Type) (s : Set α) := ∃ x : α, s = {x}

def allSingletons (α : Type) : Set (Set α) := { s : Set α | isSingleton α s }

def containsOnlySingletons (α : Type) (C : Set (Set α)) := ∀ s ∈ C, isSingleton α s

def posNat : Set Nat := { n : Nat | n > 0 }

instance : DecidablePred (fun n : Nat => n ∈ posNat) := fun n =>
  if h : 0 < n then isTrue h else isFalse h

def exactlyOne (P Q R : Prop) : Prop :=
  (P ∧ ¬ Q ∧ ¬ R) ∨
  (¬ P ∧ Q ∧ ¬ R) ∨
  (¬ P ∧ ¬ Q ∧ R)


/-! Debugging display methods -/

-- mark the inner extraction as unsafe to bypass the quotient/noncomputable checks
unsafe def finsetToListUnsafe {α : Type} (s : Finset α) : List α :=
  unsafeCast s.val

-- wrap the unsafe function in a safe, computable interface for Repr
@[implemented_by finsetToListUnsafe]
def finsetToList {α : Type} (s : Finset α) : List α := []

instance [Repr α] : Repr (Finset α) where
  reprPrec s prec := reprPrec (finsetToList s) prec


/-- Convert a finite Set of Int to a Finset for evaluation.
    Uses a large range filter approach. Works for sets with elements in range [-1000, 1000].
    Requires a DecidablePred instance for membership testing.

    Example usage:
      def S : Set Int := {0}
      instance : DecidablePred (fun x => x ∈ S) := ...
      #eval setToFinset S  -- outputs: [0] -/
def setToFinset (s : Set Int) [DecidablePred fun x => x ∈ s] : Finset Int :=
  Finset.filter (fun x => x ∈ s) (Finset.Icc (-1000) 1000)

end Defs

namespace Test

open Defs

def L : List (List Int) := [[1, 2], [3]]
def F : Finset (Finset Int) := {({1, 2} : Finset Int), ({3} : Finset Int)}
def C : Set (Set Int) := {{1, 2}, {3}}
def S : Set Int := {0}
def SS : Set (Set Int) := {{0}}

/-- Instances for setToFinset. -/
instance : DecidablePred (fun x : Int => x ∈ S) := fun x =>
  if h : x = 0 then isTrue (by subst h; rfl) else isFalse (by simp [h, S])

instance : DecidablePred (fun x : Int => x ∈ ({1, 2} : Set Int)) := fun x =>
  if h : x = 1 ∨ x = 2 then isTrue (by simp [Set.mem_insert_iff, Set.mem_singleton_iff, h])
  else isFalse (by push Not at h; simp [Set.mem_insert_iff, Set.mem_singleton_iff, h.1, h.2])

instance : DecidablePred (fun x : Int => x ∈ ({3} : Set Int)) := fun x =>
  if h : x = 3 then isTrue (by subst h; rfl) else isFalse (by simp [h])

/-- Decidable instances for the concrete test data, so the propositions can be #eval'd. -/
instance : Decidable (isSingleton Int S) :=
  isTrue ⟨0, rfl⟩

instance : Decidable (containsOnlySingletons Int SS) :=
  isTrue (by
    intro s hs
    obtain rfl : s = {0} := by simpa [SS] using hs
    exact ⟨0, rfl⟩)

instance : Decidable (exactlyOne True False False) :=
  isTrue (by simp [exactlyOne])

#eval L
#eval F
#eval setToFinset S
#eval setToFinset {1, 2}
#eval setToFinset {3}
#eval ({2, 3, 1} : Finset Int)
#eval finsetToList ({2, 3, 1} : Finset Int)
#eval ([({1, 2} : Finset Int), {3}] : List (Finset Int))
#eval (0 : Nat) ∈ posNat

#eval containsOnlySingletons Int SS
#eval isSingleton Int S
#eval exactlyOne True False False

end Test

end SetUtility
