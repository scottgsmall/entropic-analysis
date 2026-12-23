/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.RealEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The spectrum witness count `W(x,n)`

`W(x,n)` = the number of distinct primes in the prime spectrum of `x` **witnessed by
the first `n` bits**: primes `p` for which some nat-set element `m ≤ n` (i.e. a 1-bit
position `m ≤ n`, via the bridge lemma for irrational `x ∈ [0,1)`) is divisible by `p`.

This is the function proposed for complex-analytic extension (see
`papers/prime-spectra-status.md`).  We formalize it and prove its
basic theory:

* `spectrumWitnessCount_mono` — `W` is nondecreasing in `n`;
* `spectrumWitnessCount_le_primeCard` — `W(x,n) ≤ #{primes ≤ n}`;
* **`infinite_spectrum_iff_unbounded_witnessCount`** — the spectrum of `x` (for
  `x ≤ 1`) is infinite **iff** `W(x,·)` is unbounded.  So "spectrum infinite" is
  exactly "the curve `W` is unbounded on `ℕ`" — the question any analytic
  extension would have to answer.

The appendix formalizes the obstruction to the proposed complex-analytic attack:
`sin(πz)` vanishes on all of `ℤ` yet is not identically zero, so **values on
integers never determine a holomorphic function** (the identity theorem needs an
accumulation point *in the domain*, and `ℕ` has none in `ℂ`).
-/

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.openClassical false
set_option linter.style.haveILetI false

open scoped Classical

namespace SpectrumWitness

open Set Finset
open HolarchicNatSet.Defs HolarchicNatSet.Theory RealEntropy

/-! ## 1. Definition -/

/-- The primes of the spectrum of `x` witnessed by nat-set elements `≤ n`
(for irrational `x ∈ [0,1)` these are exactly the 1-bit positions `≤ n`). -/
noncomputable def spectrumWitnessFinset (x : ℝ) (n : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 n).filter fun m => m ∈ natSetOfReal x).biUnion fun m =>
    (Nat.divisors m).filter Nat.Prime

/-- `W(x,n)`: the number of distinct primes in the spectrum of `x` witnessed by
the first `n` bits. -/
noncomputable def spectrumWitnessCount (x : ℝ) (n : ℕ) : ℕ := (spectrumWitnessFinset x n).card

lemma mem_spectrumWitnessFinset_iff {x : ℝ} {p n : ℕ} :
    p ∈ spectrumWitnessFinset x n ↔
      Nat.Prime p ∧ ∃ m, 1 ≤ m ∧ m ≤ n ∧ m ∈ natSetOfReal x ∧ p ∣ m := by
  simp only [spectrumWitnessFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨m, ⟨⟨hm1, hmN⟩, hmS⟩, ⟨hpdvd, hm0⟩, hpprime⟩
    exact ⟨hpprime, m, hm1, hmN, hmS, hpdvd⟩
  · rintro ⟨hpprime, m, hm1, hmN, hmS, hpdvd⟩
    refine ⟨m, ⟨⟨hm1, hmN⟩, hmS⟩, ⟨hpdvd, ?_⟩, hpprime⟩
    omega

/-- Convenience: witnessed membership from nat-set membership directly. -/
lemma mem_spectrumWitnessFinset_of_mem_natSet {x : ℝ} {p m n : ℕ}
    (hm : m ∈ Finset.Icc 1 n) (hmem : m ∈ natSetOfReal x) (hp : Nat.Prime p) (hpdvd : p ∣ m) :
    p ∈ spectrumWitnessFinset x n := by
  rw [mem_spectrumWitnessFinset_iff]
  exact ⟨hp, m, (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2, hmem, hpdvd⟩

/-! ## 2. Basic properties -/

/-- Every witnessed prime lies in the spectrum. -/
lemma mem_spectrum_of_mem_witnessFinset {x : ℝ} {p n : ℕ}
    (hp : p ∈ spectrumWitnessFinset x n) : p ∈ primeSpectrumOfReal x := by
  rw [mem_spectrumWitnessFinset_iff] at hp
  obtain ⟨hpprime, m, hm1, hmN, hmS, hpdvd⟩ := hp
  simp only [primeSpectrumOfReal]
  rw [mem_primeDivisors_iff]
  exact ⟨hpprime, m, hmS, hpdvd⟩

/-- `W` is nondecreasing in `n`. -/
lemma spectrumWitnessFinset_mono {x : ℝ} {n n' : ℕ} (h : n ≤ n') :
    spectrumWitnessFinset x n ⊆ spectrumWitnessFinset x n' := by
  intro p hp
  rw [mem_spectrumWitnessFinset_iff] at hp ⊢
  obtain ⟨hpprime, m, hm1, hmN, hmS, hpdvd⟩ := hp
  exact ⟨hpprime, m, hm1, le_trans hmN h, hmS, hpdvd⟩

lemma spectrumWitnessCount_mono {x : ℝ} {n n' : ℕ} (h : n ≤ n') :
    spectrumWitnessCount x n ≤ spectrumWitnessCount x n' :=
  Finset.card_le_card (spectrumWitnessFinset_mono h)

/-- `W(x,n)` is at most the number of primes `≤ n` (each witnessed prime divides
some `m ≤ n`, hence is itself `≤ n`). -/
lemma spectrumWitnessCount_le_primeCard {x : ℝ} {n : ℕ} :
    spectrumWitnessCount x n ≤ ((Finset.Icc 1 n).filter Nat.Prime).card := by
  apply Finset.card_le_card
  intro p hp
  rw [mem_spectrumWitnessFinset_iff] at hp
  obtain ⟨hpprime, m, hm1, hmN, hmS, hpdvd⟩ := hp
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hp_le_m : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
  exact ⟨⟨hpprime.one_lt.le, le_trans hp_le_m hmN⟩, hpprime⟩

/-! ## 3. Infinite spectrum ⟺ unbounded witness count -/

private lemma zero_not_mem_natSetOfReal' {x : ℝ} (hx1 : x ≤ 1) : 0 ∉ natSetOfReal x := by
  simp only [natSetOfReal, realToInfiniteNatSet, mem_ofPred_eq, lazyRes, w, pow_zero,
    gt_iff_lt, not_lt]
  exact hx1

/-- **Infinite spectrum ⟺ unbounded witness count** (for `x ≤ 1`, so that `0` is
never a nat-set element and every witness is positive).  This is the precise sense
in which "the spectrum is infinite" is the statement "the curve `W(x,·)` is
unbounded on `ℕ`" — the question any proposed analytic extension of `W` would
have to answer. -/
theorem infinite_spectrum_iff_unbounded_witnessCount {x : ℝ} (hx1 : x ≤ 1) :
    (primeSpectrumOfReal x).Infinite ↔ ∀ N : ℕ, ∃ n : ℕ, N ≤ spectrumWitnessCount x n := by
  constructor
  · intro hinf N
    obtain ⟨t, ht_sub, ht_fin, ht_card⟩ := hinf.exists_subset_ncard_eq N
    have hwit : ∀ p ∈ t, ∃ m, m ∈ natSetOfReal x ∧ p ∣ m ∧ Nat.Prime p := by
      intro p hp
      have hpSpec : p ∈ primeSpectrumOfReal x := ht_sub hp
      simp only [primeSpectrumOfReal] at hpSpec
      rw [mem_primeDivisors_iff] at hpSpec
      obtain ⟨hpprime, m, hmS, hpdvd⟩ := hpSpec
      exact ⟨m, hmS, hpdvd, hpprime⟩
    choose m hmS hpdvd hpprime using hwit
    letI := ht_fin.fintype
    let m' : ℕ → ℕ := fun p => if h : p ∈ t then m p h else 0
    have hm'_eq {p : ℕ} (hp : p ∈ t) : m' p = m p hp := by simp [m', hp]
    let t' := ht_fin.toFinset
    set n := t'.sup m' with hn_def
    have hsub : t' ⊆ spectrumWitnessFinset x n := by
      intro p hp
      have hp_t : p ∈ t := by simpa [t'] using hp
      rw [mem_spectrumWitnessFinset_iff]
      have hm0 : m' p ≠ 0 := by
        rw [hm'_eq hp_t]
        intro hz
        have : (0 : ℕ) ∈ natSetOfReal x := by simpa [hz] using hmS p hp_t
        exact zero_not_mem_natSetOfReal' hx1 this
      refine ⟨hpprime p hp_t, m' p, by omega, ?_⟩
      refine ⟨?_, by rw [hm'_eq hp_t]; exact hmS p hp_t,
        by rw [hm'_eq hp_t]; exact hpdvd p hp_t⟩
      have hle : m' p ≤ t'.sup m' := Finset.le_sup (f := m') (by simpa [t'] using hp)
      simpa [hn_def] using hle
    have hcard : t'.card ≤ spectrumWitnessCount x n :=
      Finset.card_le_card hsub
    have ht'_card : t'.card = N := by
      dsimp [t']
      rw [← Set.ncard_eq_toFinset_card t ht_fin]
      exact ht_card
    refine ⟨n, ?_⟩
    rw [ht'_card] at hcard
    exact hcard
  · intro hunb hfin
    let K := hfin.toFinset.card
    obtain ⟨n, hn⟩ := hunb (K + 1)
    have hsub : spectrumWitnessFinset x n ⊆ hfin.toFinset := by
      intro p hp
      rw [Set.Finite.mem_toFinset]
      exact mem_spectrum_of_mem_witnessFinset hp
    have hcard : spectrumWitnessCount x n ≤ K := Finset.card_le_card hsub
    omega

/-! ## 4. Appendix: integer values never determine a holomorphic curve -/

/-- Cast combination: `π * (n : ℂ) = ((π * n : ℝ) : ℂ)`. -/
private lemma ofReal_pi_mul_nat (n : ℕ) : Real.pi * (n : ℂ) = ((Real.pi * n : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_natCast]

/-- `sin(πz)` vanishes at every natural number. -/
lemma sin_pi_mul_nat_eq_zero (n : ℕ) : Complex.sin (Real.pi * (n : ℂ)) = 0 := by
  rw [ofReal_pi_mul_nat, ← Complex.ofReal_sin]
  rw [show Real.pi * (n : ℝ) = (n : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi]
  norm_num

/-- Cast combination: `π * (1/2 : ℂ) = ((π/2 : ℝ) : ℂ)`. -/
private lemma ofReal_pi_mul_half : Real.pi * ((1 : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp

/-- `sin(πz)` does not vanish at `z = 1/2`. -/
lemma sin_pi_mul_half_ne_zero : Complex.sin (Real.pi * ((1 : ℂ) / 2)) ≠ 0 := by
  rw [ofReal_pi_mul_half, ← Complex.ofReal_sin, Real.sin_pi_div_two]
  norm_num

/-- **Integer values do not determine a holomorphic function.** There exist two
distinct entire functions agreeing on all of `ℤ` (namely `sin(πz)` and `0`).
The identity theorem requires an accumulation point *in the domain*; `ℤ` (and `ℕ`)
has none in `ℂ`, so no set of integer values — not even all of them — pins down a
holomorphic curve.  (Uniqueness can be recovered only with growth control:
Carlson's theorem — type `< π` in the right half-plane plus values on all of `ℕ`.)
-/
theorem integer_values_do_not_determine_holomorphic_functions :
    ∃ f g : ℂ → ℂ, (∀ n : ℕ, f (n : ℂ) = g (n : ℂ)) ∧ f ≠ g := by
  refine ⟨fun z => Complex.sin (Real.pi * z), fun _ => 0, ?_, ?_⟩
  · intro n
    simpa using sin_pi_mul_nat_eq_zero n
  · intro h
    have hhalf := congrFun h ((1 : ℂ) / 2)
    exact sin_pi_mul_half_ne_zero hhalf

end SpectrumWitness
