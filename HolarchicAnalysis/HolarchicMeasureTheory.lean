/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/
import Mathlib.Tactic.NormNum
import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicSetLikeDefs
import HolarchicAnalysis.HolarchicMeasureTheoryDefs

/-! Holarchic Set Theory Applied to Measure Theory -/

set_option linter.style.emptyLine false

namespace HolarchicMeasureTheory

namespace Theory

open MeasureTheory
open HolarchicSetLike.Defs
open HolarchicMeasureTheory.Defs


-- verify that minimalSigmaAlgebraContaining always satisfies isSigmaAlgebra
lemma isSigmaAlgebra_minimalSigmaAlgebraContaining (C : Set (Set α)) :
    isSigmaAlgebra (minimalSigmaAlgebraContaining C) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (MeasurableSpace.generateFrom C).MeasurableSet' ∅ :=
      MeasurableSpace.measurableSet_empty _
    exact h
  · intro s hs
    have hs' : MeasurableSet[MeasurableSpace.generateFrom C] s := by
      unfold minimalSigmaAlgebraContaining sigmaAlgebraOf at hs
      exact hs
    exact MeasurableSet.compl hs'
  · intro D hD hDcount
    have hmem : ∀ t, t ∈ D → MeasurableSet[MeasurableSpace.generateFrom C] t :=
      fun t ht => hD ht
    have h : MeasurableSet[MeasurableSpace.generateFrom C] (⋃₀ D) :=
      MeasurableSet.sUnion hDcount hmem
    exact h

-- Verify that the minimal sigma algebra containing C is minimal.
-- This verifies consistency of definitions of minimalSigmaAlgebraContaining
-- and isSigmaAlgebra.
lemma minimal_sigma_algebra_is_minimal (C : Set (Set α)) :
  ∀ s ∈ minimalSigmaAlgebraContaining C,
      ¬ (isSigmaAlgebra ((minimalSigmaAlgebraContaining C) \ {s})) := by
  intro s hs h
  simp only [isSigmaAlgebra, containsEmptySet, closedUnderComplement, Set.mem_sdiff,
    Set.mem_singleton_iff] at h
  obtain ⟨hEmpty, hComp, -⟩ := h
  by_cases h : s = ∅
  · -- removing ∅ itself destroys containsEmptySet
    exact hEmpty.2 h.symm
  · -- removing any other measurable set s destroys closure under complement:
    -- sᶜ remains in the restriction, but (sᶜ)ᶜ = s does not
    have hs' : MeasurableSet[MeasurableSpace.generateFrom C] s := by
      unfold minimalSigmaAlgebraContaining sigmaAlgebraOf at hs
      exact hs
    have hm : sᶜ ∈ minimalSigmaAlgebraContaining C := by
      unfold minimalSigmaAlgebraContaining sigmaAlgebraOf
      exact MeasurableSet.compl hs'
    have hne : sᶜ ≠ s := by
      intro hc
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
      have hx' : x ∈ sᶜ := by rw [hc]; exact hx
      exact hx' hx
    exact (hComp sᶜ ⟨hm, hne⟩).2 (compl_compl s)


end Theory


namespace Test

open MeasureTheory
open HolarchicSetLike.Defs
open HolarchicMeasureTheory.Defs
open HolarchicMeasureTheory.Theory


/-- Counterexamples showing that a holarchic set containing the empty set and universal
    set is not necessarily a sigma algebra, and that the minimal sigma algebra containing
    a holarchic set is not necessarily holarchic.

    Over α = Fin 3, the collection X is holarchic and contains ∅ and Set.univ,
    yet it is not a sigma algebra because it is not closed under complement
    ({0}ᶜ = {1, 2} ∉ X) or countable union ({0} ∪ {1} = {0, 1} ∉ X).

    Also, the minimal sigma algebra AX containing X is not holarchic. -/

def X : Set (Set (Fin 3)) := {∅, {0}, {1}, (Set.univ : Set (Fin 3))}
def AX : Set (Set (Fin 3)) := minimalSigmaAlgebraContaining X

example : holarchic X := by
  unfold holarchic holonicInContext holonicallyIntersect whollyIntersect nested X
  intro c hc s hs
  rcases hc with rfl|rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl|rfl
  · left; simp
  · left; simp
  · left; simp
  · left; simp
  · left; right; simp
  · left; simp
  · right; exact Set.disjoint_singleton.2 (by decide)
  · left; simp
  · left; right; simp
  · right; exact Set.disjoint_singleton.2 (by decide)
  · left; simp
  · left; simp
  · left; right; simp
  · left; right; simp
  · left; right; simp
  · left; simp

example : ∅ ∈ X := by simp [X]

example : Set.univ ∈ X := by simp [X]

example : ¬ isSigmaAlgebra X := by
  intro ⟨_, hcomp, _⟩
  rcases hcomp ({0} : Set (Fin 3)) (by simp [X]) with h|h|h|h
  · have m : (1 : Fin 3) ∈ ({0} : Set (Fin 3))ᶜ := by simp
    rw [h] at m; simp at m
  · have m : (1 : Fin 3) ∈ ({0} : Set (Fin 3))ᶜ := by simp
    rw [h] at m; simp at m
  · have m : (2 : Fin 3) ∈ ({0} : Set (Fin 3))ᶜ := by simp
    rw [h] at m; simp at m
  · have m : (0 : Fin 3) ∉ ({0} : Set (Fin 3))ᶜ := by simp
    rw [h] at m; simp at m

-- AX is not holarchic: the sets {0} ∪ {1} and ({0})ᶜ = {1, 2} are members
-- of AX but intersect partially (in {1})
example : ¬ holarchic AX := by
  have hmem0 : ({0} : Set (Fin 3)) ∈ AX := by
    unfold AX minimalSigmaAlgebraContaining sigmaAlgebraOf
    exact MeasurableSpace.measurableSet_generateFrom (by simp [X])
  have hmem1 : ({1} : Set (Fin 3)) ∈ AX := by
    unfold AX minimalSigmaAlgebraContaining sigmaAlgebraOf
    exact MeasurableSpace.measurableSet_generateFrom (by simp [X])
  have hc0 : MeasurableSet[MeasurableSpace.generateFrom X] ({0} : Set (Fin 3)) := hmem0
  have hc1 : MeasurableSet[MeasurableSpace.generateFrom X] ({1} : Set (Fin 3)) := hmem1
  have hmem01 : ({0} : Set (Fin 3)) ∪ ({1} : Set (Fin 3)) ∈ AX :=
    MeasurableSet.union hc0 hc1
  have hmem02 : ({0} : Set (Fin 3))ᶜ ∈ AX := MeasurableSet.compl hc0
  intro h
  have hih : holonicallyIntersect (({0} : Set (Fin 3)) ∪ ({1} : Set (Fin 3)))
      (({0} : Set (Fin 3))ᶜ) :=
    h _ hmem01 _ hmem02
  unfold holonicallyIntersect whollyIntersect nested at hih
  rcases hih with hn | hdis
  · rcases hn with he | he
    · -- ({0} ∪ {1}) ∩ ({0})ᶜ = ({0} ∪ {1}) is impossible,
      -- since 0 ∈ ({0} ∪ {1}) but 0 ∉ ({0})ᶜ
      have he' : (({0} : Set (Fin 3)) ∪ ({1} : Set (Fin 3))) ∩ ({0} : Set (Fin 3))ᶜ
          = (({0} : Set (Fin 3)) ∪ ({1} : Set (Fin 3))) := he
      have hm : (0 : Fin 3) ∈ ({0} : Set (Fin 3)) ∪ ({1} : Set (Fin 3)) := by simp
      rw [← he'] at hm
      simp at hm
    · -- ({0} ∪ {1}) ∩ ({0})ᶜ = ({0})ᶜ is impossible,
      -- since 2 ∈ ({0})ᶜ but 2 ∉ ({0} ∪ {1})
      have he' : (({0} : Set (Fin 3)) ∪ ({1} : Set (Fin 3))) ∩ ({0} : Set (Fin 3))ᶜ
          = ({0} : Set (Fin 3))ᶜ := he
      have hm : (2 : Fin 3) ∈ ({0} : Set (Fin 3))ᶜ := by simp
      rw [← he'] at hm
      simp at hm
  · -- Disjointness is impossible, since 1 lies in both
    have hdis' : Disjoint (({0} : Set (Fin 3)) ∪ ({1} : Set (Fin 3)))
        (({0} : Set (Fin 3))ᶜ) := hdis
    have hempty : ((({0} : Set (Fin 3)) ∪ ({1} : Set (Fin 3))) ∩ ({0} : Set (Fin 3))ᶜ)
        ⊆ ∅ :=
      Set.disjoint_iff.mp hdis'
    have hm : (1 : Fin 3) ∈ (({0} : Set (Fin 3)) ∪ ({1} : Set (Fin 3)))
        ∩ (({0} : Set (Fin 3))ᶜ) := by simp
    have h0 : (1 : Fin 3) ∈ (∅ : Set (Fin 3)) := hempty hm
    simp at h0


/-- Examples using the definitions above -/

def F : Finset (Finset (Fin 4)) := {{1, 2}, {3}}
def C : Set (Set (Fin 4)) := {{0}, {1}, {0, 1}, {2, 3}}
def A : Set (Set (Fin 4)) := minimalSigmaAlgebraContaining C
def d : Fin 4 := 2
def a : Set (Fin 4) := indistinguishableClass d A
def ic : Set (Fin 4) := indistinguishableClass 2 A

set_option linter.flexible false in -- don't warn about use of simp [Set.ext_iff]
example : {d} ∉ C := by
  simp [C, d, Set.ext_iff]
  decide

-- every generating set is a member of the sigma-algebra it generates
example : ({2, 3} : Set (Fin 4)) ∈ A := by
  unfold A minimalSigmaAlgebraContaining sigmaAlgebraOf
  exact MeasurableSpace.measurableSet_generateFrom (by simp [C, Set.ext_iff])

-- d is a member of every set of A that contains d, hence a member of its atom
example : d ∈ a := by
  unfold a indistinguishableClass filterByElement
  simp [FilterableSetLike.filter]

-- the atom is independent of the naming of its element
example : a = indistinguishableClass 2 A  := by
  rfl

example : holarchic C := by
  unfold C holarchic holonicInContext holonicallyIntersect whollyIntersect nested
  simp [Set.disjoint_iff, Set.eq_empty_iff_forall_notMem]

-- A is not holarchic: the sets {1}ᶜ = {0, 2, 3} and {0, 1} are members of A
-- but intersect partially (in {0})
example : ¬ holarchic A := by
  have hmem1 : ({1} : Set (Fin 4)) ∈ A := by
    unfold A minimalSigmaAlgebraContaining sigmaAlgebraOf
    exact MeasurableSpace.measurableSet_generateFrom (by simp [C, Set.ext_iff])
  have hmem01 : ({0, 1} : Set (Fin 4)) ∈ A := by
    unfold A minimalSigmaAlgebraContaining sigmaAlgebraOf
    exact MeasurableSpace.measurableSet_generateFrom (by simp [C, Set.ext_iff])
  have hc : MeasurableSet[MeasurableSpace.generateFrom C] ({1} : Set (Fin 4)) := hmem1
  have hmem1c : ({1} : Set (Fin 4))ᶜ ∈ A := MeasurableSet.compl hc
  intro h
  have hih : holonicallyIntersect (({1} : Set (Fin 4))ᶜ) ({0, 1} : Set (Fin 4)) :=
    h _ hmem1c ({0, 1}) hmem01
  unfold holonicallyIntersect whollyIntersect nested at hih
  rcases hih with hn | hdis
  · rcases hn with he | he
    · -- {1}ᶜ ∩ {0, 1} = {1}ᶜ is impossible, since 2 ∈ {1}ᶜ but 2 ∉ {0, 1}
      have he' : (({1} : Set (Fin 4))ᶜ ∩ ({0, 1} : Set (Fin 4))) = ({1} : Set (Fin 4))ᶜ := he
      have hm : (2 : Fin 4) ∈ ({1} : Set (Fin 4))ᶜ := by simp
      rw [← he'] at hm
      simp at hm
    · -- {1}ᶜ ∩ {0, 1} = {0, 1} is impossible, since 1 ∈ {0, 1} but 1 ∉ {1}ᶜ
      have he' : (({1} : Set (Fin 4))ᶜ ∩ ({0, 1} : Set (Fin 4))) = ({0, 1} : Set (Fin 4)) := he
      have hm : (1 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := by simp
      rw [← he'] at hm
      simp at hm
  · -- Disjointness is impossible, since 0 lies in both
    have hdis' : Disjoint (({1} : Set (Fin 4))ᶜ) ({0, 1} : Set (Fin 4)) := hdis
    have hempty : (({1} : Set (Fin 4))ᶜ ∩ ({0, 1} : Set (Fin 4))) ⊆ ∅ :=
      Set.disjoint_iff.mp hdis'
    have hm : (0 : Fin 4) ∈ ({1} : Set (Fin 4))ᶜ ∩ ({0, 1} : Set (Fin 4)) := by simp
    have h0 : (0 : Fin 4) ∈ (∅ : Set (Fin 4)) := hempty hm
    simp at h0



end Test

end HolarchicMeasureTheory
