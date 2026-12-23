/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Large 4 (mistral-large-4-0), Mistral AI
-/

import Mathlib.Tactic.NormNum
import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicNatSetDefs
import HolarchicAnalysis.HolarchicNatSetTheory
import HolarchicAnalysis.RealEntropy

/-!
# ATG-Inspired Stability of Prime Spectrum Infinitude

This file develops stability lemmas for prime spectrum infinitude, inspired by
the two-error stability framework of *Arithmetic Tensor Geometry* (OpenAI, 2026).

## Motivation

The existing reduction theorem (`infinite_primeDivisors_of_superpolynomial`)
proves:

    superpolynomial growth of countUpTo S N  ⟹  infinite prime spectrum

The converse is **false**: there exist sets with infinite prime spectrum but
sub-superpolynomial growth.  This means infinite prime spectrum is a
**strictly weaker** property than superpolynomial growth, and a direct proof
might bypass the open digit-density problem for π and e.

## ATG two-error framework analog

ATG's Theorem 2.1 proves rank lower bounds stable under two simultaneous
errors: a norm error (small in Frobenius norm) and a divisible error (entries
in 2^q ℤ).  The analog for prime spectra:

- **Divisible error**: removing Q-smooth numbers (positions whose prime
  factors all lie in a finite set Q).
- **Norm error**: adding an arbitrary set T (monotonicity ensures the spectrum
  only grows).
- **Finite-stage stability** (ATG Section 7 "boundary data" analog): if S has
  infinite prime spectrum, any k primes are captured by some finite initial
  segment S ∩ [1, M].

## Key lemmas proved here

1. `primeDivisors_mono` — monotonicity under subset
2. `infinite_primeDivisors_of_subset` — infiniteness transfers to supersets
3. `primeDivisors_sdiff_smooth_superset` — removing Q-smooth numbers preserves
   all primes outside Q in the spectrum
4. `infinite_primeDivisors_sdiff_smooth_of_infinite` — **divisible-error
   stability**: removing a finite smooth set preserves infinite spectrum
5. `primeDivisors_union_subset_union` — spectrum of union contains union of
   spectra
6. `infinite_primeDivisors_union_left` — **norm-error stability**: adding
   elements preserves infinite spectrum
7. `exists_finset_capturing_k_primes` — **finite-stage stability**: any k
   primes are captured by a finite initial segment
8. `finite_stage_stability` — any S' agreeing on [1,M] has ≥ k primes
9. `infinite_primeDivisors_iff_not_subset_smooth` — **equivalence**: infinite
   spectrum ↔ not contained in any finite smooth set
-/

set_option linter.style.emptyLine false

namespace PrimeSpectrumStability

open Set
open Filter
open HolarchicNatSet.Defs
open HolarchicNatSet.Theory

/-! ## 1. Basic monotonicity -/

/-- Prime divisors are monotone under subset: if S ⊆ T, then every prime
    dividing an element of S also divides an element of T. -/
lemma primeDivisors_mono {S T : Set ℕ} (h : S ⊆ T) :
    primeDivisors S ⊆ primeDivisors T := by
  intro p hp
  rw [mem_primeDivisors_iff] at hp ⊢
  obtain ⟨hp_prime, n, hnS, hp_dvd⟩ := hp
  exact ⟨hp_prime, n, h hnS, hp_dvd⟩

/-- If S ⊆ T and S has infinite prime spectrum, so does T. -/
lemma infinite_primeDivisors_of_subset {S T : Set ℕ}
    (h : S ⊆ T) (hinf : (primeDivisors S).Infinite) :
    (primeDivisors T).Infinite :=
  Set.Infinite.mono (primeDivisors_mono h) hinf

/-! ## 2. Smoothness and the "divisible error" analog -/

/-- The set of Q-smooth numbers: those whose prime factors all lie in Q. -/
def smoothNumbers (Q : Set ℕ) : Set ℕ :=
  {n | ∀ p, Nat.Prime p → p ∣ n → p ∈ Q}

private lemma mem_smoothNumbers_iff {Q : Set ℕ} {n : ℕ} :
    n ∈ smoothNumbers Q ↔ ∀ p, Nat.Prime p → p ∣ n → p ∈ Q :=
  Iff.rfl

/-- If p ∉ Q is in the prime spectrum of S, then p remains in the prime
    spectrum after removing Q-smooth numbers. -/
private lemma primeDivisors_sdiff_smooth_superset {S Q : Set ℕ} :
    primeDivisors S \ Q ⊆ primeDivisors (S \ smoothNumbers Q) := by
  intro p hp
  rw [Set.mem_sdiff] at hp
  obtain ⟨hpS, hpQ⟩ := hp
  rw [mem_primeDivisors_iff] at hpS ⊢
  obtain ⟨hp_prime, n, hnS, hp_dvd⟩ := hpS
  refine ⟨hp_prime, n, ?_, hp_dvd⟩
  rw [Set.mem_sdiff]
  refine ⟨hnS, ?_⟩
  intro hn_smooth
  rw [mem_smoothNumbers_iff] at hn_smooth
  exact hpQ (hn_smooth p hp_prime hp_dvd)

/-- **Divisible-error stability:** if S has infinite prime spectrum and Q is
    finite, then S \\ smoothNumbers Q also has infinite prime spectrum. -/
lemma infinite_primeDivisors_sdiff_smooth_of_infinite {S Q : Set ℕ}
    (hQfin : Q.Finite) (hinf : (primeDivisors S).Infinite) :
    (primeDivisors (S \ smoothNumbers Q)).Infinite := by
  have hinf_diff : (primeDivisors S \ Q).Infinite :=
    Set.Infinite.sdiff hinf hQfin
  exact Set.Infinite.mono primeDivisors_sdiff_smooth_superset hinf_diff

/-! ## 3. Union stability: the "norm error" analog -/

/-- The prime spectrum of a union contains the union of the prime spectra. -/
private lemma primeDivisors_union_subset_union {S T : Set ℕ} :
    primeDivisors S ∪ primeDivisors T ⊆ primeDivisors (S ∪ T) := by
  intro p hp
  rw [Set.mem_union] at hp
  rcases hp with (hpS | hpT)
  · exact primeDivisors_mono (Set.subset_union_left) hpS
  · exact primeDivisors_mono (Set.subset_union_right) hpT

/-- **Norm-error stability:** if S has infinite prime spectrum, then S ∪ T
    also has infinite prime spectrum for any T. -/
lemma infinite_primeDivisors_union_left {S T : Set ℕ}
    (hinf : (primeDivisors S).Infinite) :
    (primeDivisors (S ∪ T)).Infinite :=
  infinite_primeDivisors_of_subset (Set.subset_union_left) hinf

/-! ## 4. Finite-stage stability: the "boundary data" analog

ATG Section 7 ("Recovering a lower bound from boundary data") shows that a
lower bound on a large region can be recovered from data on its boundary.
The analog: if S has infinite prime spectrum, any k primes are captured by
some finite initial segment S ∩ [1, M].
-/

/-- If S has infinite prime spectrum and 0 ∉ S (true for nat sets of reals),
    then for any k there exists a finite initial segment S ∩ [1, M] whose
    prime spectrum contains at least k distinct primes (as a Finset). -/
lemma exists_finset_capturing_k_primes {S : Set ℕ}
    (h0 : 0 ∉ S) (hinf : (primeDivisors S).Infinite) (k : ℕ) :
    ∃ (M : ℕ) (F : Finset ℕ),
      F.card = k ∧ (∀ p ∈ F, p ∈ primeDivisors (S ∩ Set.Icc 1 M)) := by
  -- Get a finite subset of primeDivisors S with ncard = k
  obtain ⟨Fset, hFsub, hFfin, hFcard⟩ := hinf.exists_subset_ncard_eq k
  -- Provide the Fintype instance needed for toFinset
  have : Fintype Fset := hFfin.fintype
  let F : Finset ℕ := hFfin.toFinset
  have hFcard' : F.card = k := by
    rw [← Set.ncard_eq_toFinset_card Fset hFfin]
    exact hFcard
  have hFmem (p : ℕ) : p ∈ F ↔ p ∈ Fset :=
    Set.Finite.mem_toFinset (a := p) hFfin
  have hFsub' : ∀ p ∈ F, p ∈ primeDivisors S := by
    intro p hp
    rw [hFmem p] at hp
    exact hFsub hp
  -- For each p ∈ F, choose a witness n ∈ S with p ∣ n
  let witness (p : ℕ) : ℕ :=
    if hp : p ∈ F then
      Classical.choose (p := fun n => n ∈ S ∧ p ∣ n) (by
        have hpPD : p ∈ primeDivisors S := hFsub' p hp
        rw [mem_primeDivisors_iff] at hpPD
        obtain ⟨_, n, hn, hp_dvd⟩ := hpPD
        exact ⟨n, hn, hp_dvd⟩)
    else 0
  have h_witness_prop : ∀ p ∈ F, witness p ∈ S ∧ p ∣ witness p := by
    intro p hp
    dsimp [witness]
    rw [dite_eq_left hp]
    have hpPD : p ∈ primeDivisors S := hFsub' p hp
    rw [mem_primeDivisors_iff] at hpPD
    obtain ⟨_, n, hn, hp_dvd⟩ := hpPD
    exact Classical.choose_spec (p := fun n => n ∈ S ∧ p ∣ n) ⟨n, hn, hp_dvd⟩
  have h_witness_pos : ∀ p ∈ F, 1 ≤ witness p := by
    intro p hp
    have h_wit := h_witness_prop p hp
    by_contra! hlt
    have hzero : witness p = 0 := by omega
    rw [hzero] at h_wit
    exact h0 h_wit.1
  -- Take M = max of witnesses over F
  let M : ℕ := Finset.sup F witness
  have hM : ∀ p ∈ F, witness p ≤ M := by
    intro p hp; exact Finset.le_sup (f := witness) hp
  refine ⟨M, F, hFcard', fun p hp => ?_⟩
  have h_wit := h_witness_prop p hp
  have h_le_M : witness p ≤ M := hM p hp
  have h_pos : 1 ≤ witness p := h_witness_pos p hp
  have h_mem_seg : witness p ∈ S ∩ Set.Icc 1 M := by
    rw [Set.mem_inter_iff]
    exact ⟨h_wit.1, Set.mem_Icc.mpr ⟨h_pos, h_le_M⟩⟩
  rw [mem_primeDivisors_iff]
  have hp_prime : Nat.Prime p := by
    have hpPD : p ∈ primeDivisors S := hFsub' p hp
    rw [mem_primeDivisors_iff] at hpPD
    exact hpPD.1
  exact ⟨hp_prime, witness p, h_mem_seg, h_wit.2⟩

/-- **Finite-stage stability:** if S has infinite prime spectrum and 0 ∉ S,
    then for any k there exists M such that ANY S' agreeing with S on [1, M]
    has at least k distinct primes in its spectrum. -/
lemma finite_stage_stability {S : Set ℕ} (h0 : 0 ∉ S)
    (hinf : (primeDivisors S).Infinite) (k : ℕ) :
    ∃ M : ℕ, ∀ S' : Set ℕ, S' ∩ Set.Icc 1 M = S ∩ Set.Icc 1 M →
    ∃ (F : Finset ℕ), F.card = k ∧ (∀ p ∈ F, p ∈ primeDivisors S') := by
  obtain ⟨M, F, hFcard, hF⟩ := exists_finset_capturing_k_primes h0 hinf k
  refine ⟨M, fun S' hagree => ?_⟩
  refine ⟨F, hFcard, fun p hp => ?_⟩
  have hpSeg : p ∈ primeDivisors (S ∩ Set.Icc 1 M) := hF p hp
  rw [mem_primeDivisors_iff] at hpSeg ⊢
  obtain ⟨hp_prime, n, hn, hp_dvd⟩ := hpSeg
  rw [Set.mem_inter_iff] at hn
  obtain ⟨hnS, hnIcc⟩ := hn
  have hnS' : n ∈ S' := by
    have : n ∈ S' ∩ Set.Icc 1 M := by
      rw [hagree]
      exact ⟨hnS, hnIcc⟩
    exact this.1
  exact ⟨hp_prime, n, hnS', hp_dvd⟩

/-! ## 5. Equivalence: infinite spectrum ↔ not contained in any finite smooth set -/

/-- If S is contained in the Q-smooth numbers for some finite Q, then the
    prime spectrum of S is finite (contained in Q). -/
private lemma finite_primeDivisors_of_subset_smooth {S Q : Set ℕ}
    (hQfin : Q.Finite) (hsub : S ⊆ smoothNumbers Q) :
    (primeDivisors S).Finite := by
  have hPDsub : primeDivisors S ⊆ Q := by
    intro p hp
    rw [mem_primeDivisors_iff] at hp
    obtain ⟨hp_prime, n, hnS, hp_dvd⟩ := hp
    have hn_smooth : n ∈ smoothNumbers Q := hsub hnS
    rw [mem_smoothNumbers_iff] at hn_smooth
    exact hn_smooth p hp_prime hp_dvd
  exact Set.Finite.subset hQfin hPDsub

/-- **Equivalence:** S has infinite prime spectrum iff S is not contained in
    the Q-smooth numbers for any finite set Q.

    This reformulates the open problem for π: instead of proving superpolynomial
    growth, we need to show that for every finite set of primes Q, there is a
    1-bit position of π that has a prime factor outside Q. -/
theorem infinite_primeDivisors_iff_not_subset_smooth {S : Set ℕ} :
    (primeDivisors S).Infinite ↔
    ∀ (Q : Set ℕ), Q.Finite → ¬ (S ⊆ smoothNumbers Q) := by
  constructor
  · intro hinf Q hQfin hsub
    have hfin := finite_primeDivisors_of_subset_smooth hQfin hsub
    rw [Set.Infinite] at hinf
    exact hinf hfin
  · intro h
    rw [Set.Infinite]
    intro hfin
    have hsub : S ⊆ smoothNumbers (primeDivisors S) := by
      intro n hn
      rw [mem_smoothNumbers_iff]
      intro p hp_prime hp_dvd
      rw [mem_primeDivisors_iff]
      exact ⟨hp_prime, n, hn, hp_dvd⟩
    exact h (primeDivisors S) hfin hsub

/-! ## 6. Connection to the open problem for π and e

The equivalence above reformulates the open problem.  For π−3:

  **Open:** For every finite set of primes Q, there exists a 1-bit position
  n of π−3 such that n has a prime factor outside Q.

This is equivalent to the opt-in `OpenProblems.lean` capstone
`piNatSetPrimeDivisorsInfinite` but does NOT require superpolynomial growth.
It is a strictly weaker statement.

The ATG-inspired stability lemmas above provide tools for attacking this:
- `infinite_primeDivisors_sdiff_smooth_of_infinite`: if we can find ANY
  superset of S(π) with infinite prime spectrum, and that superset differs
  from S(π) by Q-smooth numbers, then S(π) also has infinite prime spectrum.
- `exists_finset_capturing_k_primes`: the infinitude is "finitely observable."
-/

end PrimeSpectrumStability
