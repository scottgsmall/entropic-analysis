/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.SpectrumAttack

/-!
# Run theorem: consecutive 1-bits force primes into the spectrum

A second, independent reduction path to infinite prime spectra (complementing the
reciprocal-sum divergence of `SpectrumReduction.lean`):

**Run theorem** (`primes_le_run_mem_spectrum`): if the binary expansion of an
irrational `x ∈ [0,1)` has a run of `L` consecutive 1-bits at positions
`m+1, …, m+L`, then every prime `p ≤ L` divides one of those positions (any `p`
consecutive integers contain a multiple of `p`), hence `p` lies in the prime
spectrum of `x`.

**Corollary** (`infinite_spectrum_of_unbounded_one_runs`): arbitrarily long runs
of 1-bits force the spectrum to contain *all* primes.

Computational status (see `results/spectrum_certification_*.txt`): the longest
one-run in the first 2³¹ bits of `e−2` has length 31, and in the first 2³⁰ bits
of `π−3` length 30 — certifying all primes ≤ 31 (resp. ≤ 30) in the respective
spectra.  Proving *unbounded* runs remains open (it is implied by normality, but
is weaker; the zero-run analysis of `SpectrumAttack.lean` shows run lengths are
governed by Diophantine approximation properties of `x`).
-/

set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace SpectrumRuns

open Set
open HolarchicNatSet.Defs HolarchicNatSet.Theory RealEntropy

/-- Among any `p` consecutive integers `(m, m+p]` there is a multiple of `p`
(namely `p * (m/p + 1)`). -/
lemma exists_dvd_in_window (m p : ℕ) (hp : 0 < p) : ∃ j, m < j ∧ j ≤ m + p ∧ p ∣ j := by
  refine ⟨p * (m / p + 1), ?_, ?_, dvd_mul_right p (m / p + 1)⟩
  · have h := Nat.mod_add_div m p
    have hmod : m % p < p := Nat.mod_lt m hp
    calc
      m = m % p + p * (m / p) := h.symm
      _ < p + p * (m / p) := Nat.add_lt_add_right hmod _
      _ = p * (m / p + 1) := by ring
  · have h := Nat.mod_add_div m p
    have hle : p * (m / p) ≤ m := by
      have hle' : p * (m / p) ≤ m % p + p * (m / p) := Nat.le_add_left _ _
      rwa [h] at hle'
    calc
      p * (m / p + 1) = p * (m / p) + p := by ring
      _ ≤ m + p := Nat.add_le_add_right hle _

/-- **Run theorem.** If the binary expansion of an irrational `x ∈ [0,1)` has 1-bits
at all positions `m+1, …, m+L` (a run of length `L`), then every prime `p ≤ L`
divides some 1-bit position, hence `p ∈ primeSpectrumOfReal x`. -/
theorem primes_le_run_mem_spectrum {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hirr : Irrational x)
    {m L : ℕ} (hrun : ∀ j, m < j → j ≤ m + L → bitR j x = 1)
    {p : ℕ} (hp : Nat.Prime p) (hpL : p ≤ L) : p ∈ primeSpectrumOfReal x := by
  obtain ⟨j, hmj, hjm, hpj⟩ := exists_dvd_in_window m p (Nat.Prime.pos hp)
  have hjL : j ≤ m + L := by omega
  have hbit : bitR j x = 1 := hrun j hmj hjL
  have hjpos : 0 < j := by omega
  have hjmem : j ∈ realToInfiniteNatSet x :=
    (mem_realToInfiniteNatSet_iff_bitR_of_irrational hx0 hx1 hirr hjpos).mpr hbit
  simp only [primeSpectrumOfReal, natSetOfReal]
  rw [mem_primeDivisors_iff]
  exact ⟨hp, j, hjmem, hpj⟩

/-- **Unbounded one-runs force an infinite spectrum.** If `x` has arbitrarily long
runs of consecutive 1-bits, then every prime divides some 1-bit position, so the
prime spectrum of `x` contains all primes and is therefore infinite. -/
theorem infinite_spectrum_of_unbounded_one_runs {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hirr : Irrational x)
    (hruns : ∀ L, ∃ m, ∀ j, m < j → j ≤ m + L → bitR j x = 1) :
    (primeSpectrumOfReal x).Infinite := by
  have hsub : {p : ℕ | Nat.Prime p} ⊆ primeSpectrumOfReal x := by
    intro p hp
    obtain ⟨m, hm⟩ := hruns p
    exact primes_le_run_mem_spectrum hx0 hx1 hirr hm hp (le_refl p)
  exact Set.Infinite.mono hsub Nat.infinite_setOfPred_prime

end SpectrumRuns
