/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicSetLikeDefs


/-! Theory of Holarchic Sets -/

set_option linter.style.emptyLine false

open Set
open Finset

namespace HolarchicSet

namespace Theory

open HolarchicSetLike.Defs
open SetUtility.Defs


/-! Lemma showing that the multi-laminar property is exactly equivalent to the
    holarchic property. -/

lemma multi_laminar_iff_holarchic (C : Set (Set α)) :
  multiLaminar C ↔ holarchic C := by
  unfold multiLaminar holarchic holonicInContext holonicallyIntersect whollyIntersect nested
  simp


/-! Lemmas characterizing how the empty set ∅ intersects with a generic set s.
    The empty set is a unique case, the only set that is both disjoint from and
    wholly intersecting every arbitrary set s in any arbitrary universe α. -/

lemma empty_set_nested (s : Set α) : nested ∅ s := by
  unfold nested
  simp

lemma empty_set_disjoint {α} (s : Set α) : Disjoint ∅ s := by
  simp

lemma empty_set_wholly_intersects {α} (s : Set α) : whollyIntersect ∅ s := by
  unfold whollyIntersect nested
  simp

lemma empty_set_holonically_intersects {α} (s : Set α) : holonicallyIntersect ∅ s := by
  unfold holonicallyIntersect whollyIntersect nested
  simp

/-- The empty set is the only set s that is both disjoint from and intersects wholly with every
    generic non-empty set t. -/
lemma disjoint_and_wholly_intersect_imp_empty (s t : Set α)
  (hd : Disjoint s t) (hw : whollyIntersect s t) (hne : Nonempty t) :
  s = ∅ := by
  rw [Set.disjoint_iff_inter_eq_empty] at hd
  rcases hw with h1 | h2
  · -- Case 1: s ∩ t = s (with `SetLike.coe` wrappers, definitionally the identity here)
    change s ∩ t = s at h1
    rw [hd] at h1
    exact h1.symm
  · -- Case 2: s ∩ t = t
    change s ∩ t = t at h2
    rw [hd] at h2
    rw [← h2] at hne
    -- hne is now `∅.Nonempty`, which means `∃ x, x ∈ ∅`
    rcases hne with ⟨x, hx⟩
    -- hx has the type `x ∈ ∅`. Lean knows this is structurally False.
    exact False.elim hx


/-! Lemmas characterizing how a singleton set {x} in universe α intersects with
    a generic set s in universe α -/

lemma singleton_holonically_intersects (x : α) (s : Set α) :
  holonicallyIntersect {x} s := by
  unfold holonicallyIntersect whollyIntersect
  by_cases hx : x ∈ s
  · left; left; exact (Set.inter_eq_left).mpr (Set.singleton_subset_iff.mpr hx)
  · right; exact Set.disjoint_singleton_left.mpr hx


/-! Lemmas characterizing how two generic sets intersect. -/

lemma partially_intersect_imp_not_disjoint (s t : Set α) :
  partiallyIntersect s t → ¬ Disjoint s t := by
  unfold partiallyIntersect
  -- `grind` cannot discharge `Disjoint` for sets directly; rewrite via inter
  rintro ⟨x, y, z, _, _, _, _, hz_s, hz_t⟩
  exact fun h => (Set.not_disjoint_iff.mpr ⟨z, hz_s, hz_t⟩) h

lemma partially_intersect_imp_not_empty (s t : Set α) :
  partiallyIntersect s t → ((s ≠ ∅) ∧ (t ≠ ∅)):= by
  unfold partiallyIntersect
  -- `grind` fails on the `SetLike` membership instances; case manually
  rintro ⟨x, y, z, hx_s, hx_not_t, hy_t, hy_not_s, -, -⟩
  exact ⟨fun h => (Set.eq_empty_iff_forall_notMem.mp h x hx_s),
         fun h => (Set.eq_empty_iff_forall_notMem.mp h y hy_t)⟩

lemma disjoint_imp_not_partially_intersect (s t : Set α) :
  Disjoint s t → ¬ partiallyIntersect s t := by
  unfold partiallyIntersect
  rintro hdis ⟨x, y, z, hx_s, hx_not_t, hy_t, hy_not_s, hz_s, hz_t⟩
  have hz : z ∈ s ∩ t := ⟨hz_s, hz_t⟩
  rw [Set.disjoint_iff_inter_eq_empty] at hdis
  rw [hdis] at hz
  exact hz

lemma partially_intersect_imp_not_wholly_intersect (s t : Set α) :
  partiallyIntersect s t → ¬ whollyIntersect s t := by
  unfold whollyIntersect partiallyIntersect nested
  rintro ⟨x, y, _, hx_in_s, hx_not_in_t, hy_in_t, hy_not_in_s, _, _⟩ (h | h)
  · exact hx_not_in_t (h.symm.subset hx_in_s).2
  · exact hy_not_in_s (h.symm.subset hy_in_t).1

lemma wholly_intersect_imp_not_partially_intersect (s t : Set α) :
    whollyIntersect s t → ¬ partiallyIntersect s t := by
  unfold whollyIntersect partiallyIntersect nested
  rintro (h | h) ⟨x, y, _, hx_in_s, hx_not_in_t, hy_in_t, hy_not_in_s, _, _⟩
  · exact hx_not_in_t (h.symm.subset hx_in_s).2
  · exact hy_not_in_s (h.symm.subset hy_in_t).1


/-! Lemmas showing how our three characterizations of intersection
    (whole, partial, and disjoint) are pairwise mutually exclusive. -/

/-- Sets s and t cannot intersect both partially and wholly Note: `nested` is stated via
    `SetLike.coe`, which defeats `grind`; case manually by turning each equality into a subset
    fact. -/
lemma partially_intersect_wholly_intersect_exclusive (s t : Set α) :
  ¬ ((partiallyIntersect s t) ∧ (whollyIntersect s t)) := by
  unfold partiallyIntersect whollyIntersect nested
  rintro ⟨⟨x, y, _, hx_in_s, hx_not_in_t, hy_in_t, hy_not_in_s, _, _⟩, h | h⟩
  · exact hx_not_in_t (h.symm.subset hx_in_s).2
  · exact hy_not_in_s (h.symm.subset hy_in_t).1

/-- Sets s and t cannot both intersect partially and be disjoint. -/
lemma partially_intersect_disjoint_exclusive (s t : Set α) :
  ¬ ((partiallyIntersect s t) ∧ (Disjoint s t)) := by
  unfold partiallyIntersect
  rintro ⟨⟨x, y, z, hx_s, hx_not_t, hy_t, hy_not_s, hz_s, hz_t⟩, hdis⟩
  have hz : z ∈ s ∩ t := ⟨hz_s, hz_t⟩
  rw [Set.disjoint_iff_inter_eq_empty] at hdis
  rw [hdis] at hz
  exact hz

/-- Two *non-empty* sets cannot both intersect wholly and be disjoint Note: `nested` is stated
    via `SetLike.coe`, which defeats `grind`; case manually by turning each equality into a
    subset fact. -/
lemma wholly_intersect_disjoint_exclusive_for_nonempty (s t : Set α) (hs : s ≠ ∅) (ht : t ≠ ∅) :
  ¬ ((whollyIntersect s t) ∧ (Disjoint s t)) := by
  unfold whollyIntersect nested
  rintro ⟨(h | h), hd⟩
  · -- Case 1: s ∩ t = s (with `SetLike.coe` wrappers, definitionally the identity here)
    change s ∩ t = s at h
    rw [Set.disjoint_iff_inter_eq_empty] at hd
    rw [hd] at h
    exact hs h.symm
  · -- Case 2: s ∩ t = t
    change s ∩ t = t at h
    rw [Set.disjoint_iff_inter_eq_empty] at hd
    rw [hd] at h
    exact ht h.symm

/-- A non-disjoint pair of sets must intersect either partially or wholly, but not both. Note:
    `nested` is stated via `SetLike.coe`, which defeats `grind`; case manually by turning each
    equality into a subset fact. -/
lemma non_disjoint_intersect_partially_xor_wholly (s t : Set α) (hst : ¬ Disjoint s t) :
  Xor (whollyIntersect s t) (partiallyIntersect s t) := by
  unfold Xor whollyIntersect partiallyIntersect nested
  rw [Set.disjoint_iff_inter_eq_empty] at hst
  -- hst : s ∩ t ≠ ∅
  by_cases h1 : s ∩ t = s
  · -- Case 1: s ∩ t = s, so s ⊆ t, thus whollyIntersect (s ∩ t = s)
    left
    refine ⟨Or.inl h1, ?_⟩
    rintro ⟨x, y, z, hx_s, hx_not_t, hy_t, hy_not_s, hz_s, hz_t⟩
    exact hx_not_t (h1.symm.subset hx_s).2
  · by_cases h2 : s ∩ t = t
    · -- Case 2: s ∩ t = t, so t ⊆ s, thus whollyIntersect (s ∩ t = t)
      left
      refine ⟨Or.inr h2, ?_⟩
      rintro ⟨x, y, z, hx_s, hx_not_t, hy_t, hy_not_s, hz_s, hz_t⟩
      exact hy_not_s (h2.symm.subset hy_t).1
    · -- Case 3: neither equality holds, so s ∩ t is a proper part of both:
      -- this gives partiallyIntersect and rules out whollyIntersect
      have hx : ∃ x, x ∈ s ∧ x ∉ t := by
        by_contra h
        push Not at h
        exact h1 (Set.inter_eq_left.mpr h)
      have hy : ∃ y, y ∈ t ∧ y ∉ s := by
        by_contra h
        push Not at h
        exact h2 (Set.inter_eq_right.mpr h)
      obtain ⟨x, hx_s, hx_not_t⟩ := hx
      obtain ⟨y, hy_t, hy_not_s⟩ := hy
      obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hst
      right
      refine ⟨⟨x, y, z, hx_s, hx_not_t, hy_t, hy_not_s, hz.1, hz.2⟩, ?_⟩
      rintro (h | h)
      · exact hx_not_t (h.symm.subset hx_s).2
      · exact hy_not_s (h.symm.subset hy_t).1

/-! Lemmas showing consistency of definitions -/

/-- Rewriting step: y is indistinguishable from x in context C exactly when no member of C
    contains x but not y. -/
lemma indistinguishable_iff_not_separated [DecidableEq α] (x y : α) (C : Set (Set α)) :
  indistinguishableInContext x y C ↔ ¬ ∃ S ∈ C, x ∈ S ∧ y ∉ S := by
  unfold indistinguishableInContext indistinguishableClass filterByElement
  simp [FilterableSetLike.filter]

/-- Elements x and y are distinguishable in context C exactly when each fails to be
    indistinguishable from the other. Note that a one-directional separation is not enough: in C
    = {{x}}, y is not indistinguishable from x (the set {x} contains x but not y), yet x and y
    are still not distinguishable in C, since no member of C contains y. Hence this iff needs
    both directions. -/
lemma distinguishable_iff_not_indistinguishable [DecidableEq α] (x y : α) (C : Set (Set α)) :
  distinguishableInContext x y C ↔
    (¬ indistinguishableInContext x y C ∧ ¬ indistinguishableInContext y x C) := by
  rw [indistinguishable_iff_not_separated x y C, indistinguishable_iff_not_separated y x C]
  simp only [not_not]
  unfold distinguishableInContext distinguishableBy
  constructor
  · rintro ⟨X, Y, hX, hY, (⟨hxX, hxY, hyY, hyX⟩ | ⟨hxY, hxX, hyX, hyY⟩)⟩
    · exact ⟨⟨X, hX, hxX, hyX⟩, ⟨Y, hY, hyY, hxY⟩⟩
    · exact ⟨⟨Y, hY, hxY, hyY⟩, ⟨X, hX, hyX, hxX⟩⟩
  · rintro ⟨⟨S, hS, hxS, hyS⟩, ⟨T, hT, hyT, hxT⟩⟩
    exact ⟨S, T, hS, hT, Or.inl ⟨hxS, hxT, hyT, hyS⟩⟩


/-! Lemmas for proving/disproving holarchicity -/

lemma partially_intersect_imp_not_holonically_intersect (s t : Set α) :
  partiallyIntersect s t → ¬ holonicallyIntersect s t := by
  -- `grind` fails on the `SetLike.coe` wrappers and `Disjoint`; reuse the
  -- already-proven exclusion lemmas for the two disjuncts.
  intro hp h
  rcases h with h | h
  · exact partially_intersect_imp_not_wholly_intersect s t hp h
  · exact partially_intersect_imp_not_disjoint s t hp h

lemma partially_intersect_holonically_intersect_exclusive (s t : Set α) :
  ¬ ((partiallyIntersect s t) ∧ (holonicallyIntersect s t)) := by
  rintro ⟨hp, hq⟩
  exact partially_intersect_imp_not_holonically_intersect s t hp hq

lemma partition_pairwise_disjoint (C : Set (Set α)) (hC : Setoid.IsPartition C) :
  C.PairwiseDisjoint id := by
  exact hC.pairwiseDisjoint

lemma holonic_in_context_imp_holonic_in_subcontext (s : Set α) (C D : Set (Set α)) :
  (holonicInContext s C) ∧ (D ⊆ C) → holonicInContext s D := by
  unfold holonicInContext
  grind

/-- Counterexample refuting complement closure of `holonicInContext`: the statement
    `holonicInContext s C → holonicInContext sᶜ Cᶜ` is FALSE in general. With α = Nat, s = {1}, C
    = ∅ the hypothesis holds vacuously, yet the conclusion fails: Cᶜ = univ contains t = {1, 2},
    and {1}ᶜ ∩ {1, 2} = {2} is neither nested nor disjoint. -/
lemma holonic_in_context_complement_counterexample :
    holonicInContext ({1} : Set Nat) ∅ ∧
    ¬ holonicInContext ({1} : Set Nat)ᶜ (∅ : Set (Set Nat))ᶜ := by
  refine ⟨?_, ?_⟩
  · intro t ht
    exact absurd ht (by simp)
  · intro hc
    have h12 := hc ({1, 2} : Set Nat) (by simp)
    unfold holonicallyIntersect whollyIntersect nested at h12
    rcases h12 with h | h
    · -- nested splits into {1}ᶜ ∩ {1, 2} = {1}ᶜ or = {1, 2}
      rcases h with h | h
      · -- = {1}ᶜ: 3 ∈ {1}ᶜ, so 3 ∈ {1, 2}, absurd
        have h3c : (3 : Nat) ∈ ({1} : Set Nat)ᶜ := by simp
        have h3t : (3 : Nat) ∈ ({1, 2} : Set Nat) := (h.symm.subset h3c).2
        simp at h3t
      · -- = {1, 2}: 1 ∈ {1, 2}, so 1 ∈ {1}ᶜ, absurd
        have h1t : (1 : Nat) ∈ ({1, 2} : Set Nat) := by simp
        have h1c : (1 : Nat) ∈ ({1} : Set Nat)ᶜ := (h.symm.subset h1t).1
        simp at h1c
    · -- Disjoint {1}ᶜ {1, 2}: but 2 is in both, absurd
      have h2c : (2 : Nat) ∈ ({1} : Set Nat)ᶜ := by simp
      have h2t : (2 : Nat) ∈ ({1, 2} : Set Nat) := by simp
      exact (Set.not_disjoint_iff.mpr ⟨2, h2c, h2t⟩) h


/-! Theorems characterizing how two sets can intersect. -/

/-- Any two sets s and t in universe α must intersect in at least one of three ways. (Note that s
    and/or t may be empty.). -/
theorem sets_intersect_at_least_one_way (s t : Set α) :
  (partiallyIntersect s t) ∨ (whollyIntersect s t) ∨ (Disjoint s t) := by
  -- Use previous two lemmas: whollyIntersect and partiallyIntersect are mutually exclusive
  -- So we need to show one of the three cases covers all possibilities
  by_cases h_disj : Disjoint s t
  · -- Case 1: Sets are disjoint
    right; right; exact h_disj
  · -- Case 2: Sets are not disjoint, so s ∩ t ≠ ∅
    -- Now we need partiallyIntersect ∨ whollyIntersect
    -- By wholly_intersect_imp_not_partially_intersect, these cannot both hold
    by_cases hs : s ⊆ t
    · -- Case 2a: s ⊆ t, so s ∩ t = s, thus whollyIntersect
      right; left; unfold whollyIntersect nested; left; exact Set.inter_eq_left.mpr hs
    · -- Case 2b: s ⊄ t, so there exists x ∈ s with x ∉ t
      simp only [Set.not_subset] at hs
      obtain ⟨x, hx_s, hx_not_t⟩ := hs
      -- By partially_intersect_imp_not_wholly_intersect, if we can show partiallyIntersect,
      -- we know whollyIntersect is false, so we don't need to check it
      by_cases ht : t ⊆ s
      · -- Case 2b1: t ⊆ s, so s ∩ t = t, thus whollyIntersect
        right; left; unfold whollyIntersect; right; exact Set.inter_eq_right.mpr ht
      · -- Case 2b2: t ⊄ s, so there exists y ∈ t with y ∉ s
        -- Together with x and a common element z, this gives partiallyIntersect
        simp only [Set.not_subset] at ht
        obtain ⟨y, hy_t, hy_not_s⟩ := ht
        have h_inter_nonempty : (s ∩ t).Nonempty := by
          rw [Set.disjoint_iff_inter_eq_empty] at h_disj
          exact Set.nonempty_iff_ne_empty.mpr h_disj
        obtain ⟨z, hz⟩ := h_inter_nonempty
        left
        unfold partiallyIntersect
        use x, y, z
        simp [hx_s, hx_not_t, hy_t, hy_not_s, hz.1, hz.2]

/-- Two *non-empty* sets s and t in universe α must intersect in exactly one of three ways:
    whole, partial, or disjoint. -/
theorem nonempty_sets_intersect_exactly_one_way (s t : Set α) (hs : s ≠ ∅) (ht : t ≠ ∅) :
  exactlyOne (partiallyIntersect s t) (whollyIntersect s t) (Disjoint s t) := by
    unfold exactlyOne
    by_cases h_disj : Disjoint s t
    · -- Case: Disjoint
      have h_not_partial : ¬ partiallyIntersect s t :=
        disjoint_imp_not_partially_intersect s t h_disj
      have h_not_wholly : ¬ whollyIntersect s t := by
        intro h_wholly
        exact wholly_intersect_disjoint_exclusive_for_nonempty s t hs ht ⟨h_wholly, h_disj⟩
      right; right
      exact ⟨h_not_partial, h_not_wholly, h_disj⟩
    · -- Case: Not disjoint
      have h_not_disj : ¬ Disjoint s t := h_disj
      have h_inter_nonempty : (s ∩ t).Nonempty := by
        rw [Set.disjoint_iff_inter_eq_empty] at h_disj
        exact Set.nonempty_iff_ne_empty.mpr h_disj
      by_cases h_wholly : whollyIntersect s t
      · -- Subcase: whollyIntersect
        have h_not_partial : ¬ partiallyIntersect s t :=
          wholly_intersect_imp_not_partially_intersect s t h_wholly
        right; left
        exact ⟨h_not_partial, h_wholly, h_not_disj⟩
      · -- Subcase: not whollyIntersect and not disjoint
        have h_not_wholly := h_wholly
        -- Prove partiallyIntersect
        unfold whollyIntersect nested at h_wholly
        push Not at h_wholly
        obtain ⟨h_ne_s, h_ne_t⟩ := h_wholly
        -- s ∩ t ≠ s means ∃ x ∈ s, x ∉ t
        have ⟨x, hx_s, hx_not_t⟩ : ∃ x, x ∈ s ∧ x ∉ t := by
          by_contra h
          push Not at h
          have h_subset : s ⊆ t := by
            intro a ha
            specialize h a ha
            simpa using h
          have : s ∩ t = s := Set.inter_eq_left.mpr h_subset
          exact h_ne_s this
        -- s ∩ t ≠ t means ∃ y ∈ t, y ∉ s
        have ⟨y, hy_t, hy_not_s⟩ : ∃ y, y ∈ t ∧ y ∉ s := by
          by_contra h
          push Not at h
          have h_subset : t ⊆ s := by
            intro a ha
            specialize h a ha
            simpa using h
          have : s ∩ t = t := Set.inter_eq_right.mpr h_subset
          exact h_ne_t this
        -- s ∩ t ≠ ∅ means ∃ z ∈ s ∩ t
        obtain ⟨z, hz⟩ := h_inter_nonempty
        -- Now we have x, y, z satisfying partiallyIntersect
        have h_partial : partiallyIntersect s t := by
          unfold partiallyIntersect
          use x, y, z
          simp [hx_s, hx_not_t, hy_t, hy_not_s, hz.1, hz.2]
        left
        exact ⟨h_partial, h_not_wholly, h_not_disj⟩


/-! Theorems showing holarchic properties of the empty set. -/

/-- The empty set is a holon in any context from any universe. -/
theorem empty_set_holonic_in_context (C : Set (Set α)) :
  holonicInContext ∅ C := by
  unfold holonicInContext
  intro s _
  exact empty_set_holonically_intersects s

/-- The empty set itself is a (trivial) holarchy in any universe. -/
theorem empty_set_holarchic : holarchic (∅ : Set (Set α)) := by
  unfold holarchic
  simp


/-! Theorems showing holarchic properties of singleton sets. -/

/-- The singleton {x} is a holon in any context whose universe contains x. -/
theorem singleton_holonic_in_context (x : α) (C : Set (Set α)) :
  holonicInContext {x} C := by
  unfold holonicInContext
  intro s _
  exact singleton_holonically_intersects x s

/-- The set of all possible singletons in a universe is a holarchy. -/
theorem set_of_all_singletons_holarchic {α : Type} :
  holarchic (allSingletons α) := by
  intro s hs
  obtain ⟨a, rfl⟩ := hs
  exact singleton_holonic_in_context a (allSingletons α)

/-- Any collection of singletons in a universe is a holarchy. -/
theorem set_of_only_singletons_holarchic (C : Set (Set α)) (hC : containsOnlySingletons α C) :
  holarchic C := by
  intro s hs
  obtain ⟨x, rfl⟩ := hC s hs
  exact singleton_holonic_in_context x C


/-! Theorems characterizing specific kinds of collections (sets of sets) that are holarchic -/

/-- Any pairwise disjoint collection C of sets in universe α is a holarchy. -/
theorem pairwise_disjoint_imp_holarchic (C : Set (Set α)) :
  C.PairwiseDisjoint id → holarchic C := by
  unfold holarchic holonicInContext holonicallyIntersect whollyIntersect nested
  intro hC c hc s hs
  by_cases hcs : c = s
  · subst hcs
    left; left; exact Set.inter_self _
  · right; exact hC hc hs hcs

/-- Any partition P of a universe α into pairwise disjoint sets is a holarchy. -/
theorem partition_holarchic (P : Set (Set α)) (hP : Setoid.IsPartition P) :
  holarchic P := by
  apply pairwise_disjoint_imp_holarchic
  exact hP.pairwiseDisjoint

/-- Any subset D of a holarchy C is holarchic. -/
theorem subset_of_holarchic_set_holarchic (C D : Set (Set α)) (hC : holarchic C) (hDC : D ⊆ C) :
  holarchic D := by
  unfold holarchic at *
  intro hD hD_mem
  have hD_in_C : hD ∈ C := hDC hD_mem
  have h_holonic : holonicInContext hD C := hC hD hD_in_C
  exact holonic_in_context_imp_holonic_in_subcontext hD C D ⟨h_holonic, hDC⟩

/-- Counterexample refuting complement closure of `holarchic`: the statement `holarchic C →
    holarchic Cᶜ` is FALSE in general. The empty collection is always a (trivial) holarchy, but
    its complement ∅ᶜ = univ is not: it contains {1, 2} and {2, 3}, whose intersection {2} is
    neither nested nor disjoint. -/
lemma complement_of_holarchic_set_counterexample :
    holarchic (∅ : Set (Set Nat)) ∧ ¬ holarchic (∅ : Set (Set Nat))ᶜ := by
  refine ⟨empty_set_holarchic, ?_⟩
  intro hc
  have h12 : ({1, 2} : Set Nat) ∈ (∅ : Set (Set Nat))ᶜ := by simp
  have h23 : ({2, 3} : Set Nat) ∈ (∅ : Set (Set Nat))ᶜ := by simp
  have h := hc {1, 2} h12 {2, 3} h23
  unfold holonicallyIntersect whollyIntersect nested at h
  rcases h with h | h
  · -- nested splits into {1, 2} ∩ {2, 3} = {1, 2} or = {2, 3}
    rcases h with h | h
    · -- = {1, 2}: 1 ∈ {1, 2}, so 1 ∈ {2, 3}, absurd
      have h1m : (1 : Nat) ∈ ({1, 2} : Set Nat) := by simp
      have h1n : (1 : Nat) ∈ ({2, 3} : Set Nat) := (h.symm.subset h1m).2
      simp at h1n
    · -- = {2, 3}: 3 ∈ {2, 3}, so 3 ∈ {1, 2}, absurd
      have h3n : (3 : Nat) ∈ ({2, 3} : Set Nat) := by simp
      have h3m : (3 : Nat) ∈ ({1, 2} : Set Nat) := (h.symm.subset h3n).1
      simp at h3m
  · -- Disjoint {1, 2} {2, 3}: but 2 is in both, absurd
    have h2m : (2 : Nat) ∈ ({1, 2} : Set Nat) := by simp
    have h2n : (2 : Nat) ∈ ({2, 3} : Set Nat) := by simp
    exact (Set.not_disjoint_iff.mpr ⟨2, h2m, h2n⟩) h



namespace Test

-- Test lemmas related to holarchic sets

example : ¬ holonicallyIntersect ({1, 2} : Set Nat) ({2, 3} : Set Nat) := by
  have h : partiallyIntersect ({1, 2} : Set Nat) ({2, 3} : Set Nat) := by
    unfold partiallyIntersect
    use 1, 3, 2
    simp
  apply partially_intersect_imp_not_holonically_intersect
  exact h

variable (s t : Set α) (x y : α)
example : s ⊆ t ∨ t ⊆ s ↔ ¬∃ x y, x ≠ y ∧ x ∈ s ∧ x ∉ t ∧ y ∈ t ∧ y ∉ s := by
  grind

-- Test theorems related to holarchic sets

def fs1 : Finset Nat := {1, 2, 3}
def s1 : Set Nat := {1, 2, 3}
def ps1 : Set (Set Nat) := powerset s1
def psf1 : Finset (Finset Nat) := powerset fs1

example : {1, 2} ⊆ fs1 := by trivial
example : {1, 2} ∈ powerset fs1 := by trivial

example : ¬∀ h ∈ s1.powerset, ∀ s ∈ s1.powerset, (h ⊆ s ∨ s ⊆ h) ∨ Disjoint h s := by
  by_contra h
  have h12 : ({1, 2} : Set Nat) ∈ s1.powerset := by simp [s1]
  have h23 : ({2, 3} : Set Nat) ∈ s1.powerset := by simp [s1]
  have := h ({1, 2} : Set Nat) h12 ({2, 3} : Set Nat) h23
  cases this with
  | inl h_sub =>
    cases h_sub with
    | inl h_sub =>
      have h1_mem : (1 : Nat) ∈ ({1, 2} : Set Nat) := by simp
      have h1_not_mem : (1 : Nat) ∉ ({2, 3} : Set Nat) := by simp
      exact h1_not_mem (h_sub h1_mem)
    | inr h_sub =>
      have h3_mem : (3 : Nat) ∈ ({2, 3} : Set Nat) := by simp
      have h3_not_mem : (3 : Nat) ∉ ({1, 2} : Set Nat) := by simp
      exact h3_not_mem (h_sub h3_mem)
  | inr h_disj =>
    have h2_mem_12 : (2 : Nat) ∈ ({1, 2} : Set Nat) := by simp
    have h2_mem_23 : (2 : Nat) ∈ ({2, 3} : Set Nat) := by simp
    rw [Set.disjoint_iff_inter_eq_empty] at h_disj
    have : (2 : Nat) ∈ ({1, 2} : Set Nat) ∩ ({2, 3} : Set Nat) := by simp
    rw [h_disj] at this
    simp at this

example : ¬ holarchic ps1 := by
  by_contra h
  have h12 : ({1, 2} : Set Nat) ∈ ps1 := by simp [ps1, s1]
  have h23 : ({2, 3} : Set Nat) ∈ ps1 := by simp [ps1, s1]
  have := h ({1, 2} : Set Nat) h12 ({2, 3} : Set Nat) h23
  unfold holonicInContext holonicallyIntersect whollyIntersect at this
  cases this with
  | inl h_wholly =>
    cases h_wholly with
    | inl h_sub =>
      -- h_sub : {1, 2} ∩ {2, 3} = {1, 2}
      have h1_mem : (1 : Nat) ∈ ({1, 2} : Set Nat) := by simp
      have h1_not_mem : (1 : Nat) ∉ ({2, 3} : Set Nat) := by simp
      -- Since {1, 2} ∩ {2, 3} = {1, 2}, we have 1 ∈ {1, 2} ∩ {2, 3}
      have h1_in_inter : (1 : Nat) ∈ ({1, 2} ∩ {2, 3} : Set Nat) :=
        h_sub.symm.subset h1_mem
      -- But 1 ∈ {1, 2} ∩ {2, 3} means 1 ∈ {2, 3}
      have : (1 : Nat) ∈ ({2, 3} : Set Nat) := h1_in_inter.2
      exact h1_not_mem this
    | inr h_sub =>
      -- h_sub : {1, 2} ∩ {2, 3} = {2, 3}
      have h3_mem : (3 : Nat) ∈ ({2, 3} : Set Nat) := by simp
      have h3_not_mem : (3 : Nat) ∉ ({1, 2} : Set Nat) := by simp
      -- Since {1, 2} ∩ {2, 3} = {2, 3}, we have 3 ∈ {1, 2} ∩ {2, 3}
      have h3_in_inter : (3 : Nat) ∈ ({1, 2} ∩ {2, 3} : Set Nat) :=
        h_sub.symm.subset h3_mem
      -- But 3 ∈ {1, 2} ∩ {2, 3} means 3 ∈ {1, 2}
      have : (3 : Nat) ∈ ({1, 2} : Set Nat) := h3_in_inter.1
      exact h3_not_mem this
  | inr h_disj =>
    have h2_mem_12 : (2 : Nat) ∈ ({1, 2} : Set Nat) := by simp
    have h2_mem_23 : (2 : Nat) ∈ ({2, 3} : Set Nat) := by simp
    -- `h_disj` carries `SetLike.coe` wrappers, so a forward `rw` fails to match;
    -- rewrite the empty membership backwards instead.
    have h_void : (2 : Nat) ∈ (∅ : Set Nat) := by
      rw [← Set.disjoint_iff_inter_eq_empty.mp h_disj]
      exact ⟨h2_mem_12, h2_mem_23⟩
    exact absurd h_void (by simp)


end Test

end Theory

end HolarchicSet
