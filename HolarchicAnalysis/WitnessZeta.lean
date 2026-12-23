/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.SpectrumWitness
import Mathlib.Analysis.PSeries

/-!
# The witness zeta function `G_x(s)` and the residue-theorem dictionary

Constructs the complex-analytic object proposed for a residue-theorem attack on the
prime spectrum:

* `spectrumPrimeFinset x N` / `spectrumPrimeCount x N` (= `V(x,N)`): the spectrum
  primes `≤ N` — the Dirichlet cutoff.  At `s = 0` the partial sums of `G_x` are
  exactly `V(x,N)` (`partialSum_witnessZeta_zero`), and `V` is unbounded iff the
  spectrum is infinite (`infinite_spectrum_iff_unbounded_spectrumPrimeCount`).
  So **"`G_x` converges at `s = 0`" ⟺ "the spectrum is finite"** — the analytic
  question and the combinatorial question are the same question.
* `witnessZeta x s` = `G_x(s) = Σ_{p ∈ spectrum(x)} p^{-s}` (zero-extended tsum
  over `ℕ`; equals the tsum over the spectrum subtype), proved summable for `s > 1`
  (`summable_witnessZeta`) by domination against the p-series, with the explicit
  bound `G_x(s) ≤ Σ_n n^{-s}` (`witnessZeta_le_pSeries`).
* `witnessCount_le_spectrumPrimeCount`: `W(x,n) ≤ V(x,n)`.

The wild conjecture built on this (see
`docs/negative-results/residue-attack-limitations.md`): `G_x` extends meromorphically
past `Re s = 1` with a logarithmic singularity at `s = 1` whose coefficient
`δ_x > 0` is the density of witnessed primes; Perron's formula plus the residue
theorem then gives `V(x,N) ~ δ_x · N / log N`, proving the spectrum infinite.
The classical template is `ζ(s)` → Perron → residues → PNT.  The honest
obstruction: random Dirichlet series have natural boundaries, and the bit power
series `B_x(z) = Σ bit_m(x) z^m` (with `B_x(1/2) = x`, cf. `r_rInvFun`) has
integer coefficients and radius 1, so by the Pólya–Carlson theorem it is either
rational or has `|z| = 1` as a natural boundary — irrational `x` forces the
latter.
-/

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.style.openClassical false
set_option linter.style.haveILetI false

open scoped Classical

namespace WitnessZeta

open Set Finset
open HolarchicNatSet.Defs HolarchicNatSet.Theory RealEntropy SpectrumWitness

/-! ## 1. The Dirichlet cutoff `V(x,N)` -/

/-- The spectrum primes `≤ N` (the Dirichlet cutoff for the witness zeta series). -/
noncomputable def spectrumPrimeFinset (x : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun p => p ∈ primeSpectrumOfReal x

/-- `V(x,N)`: the number of spectrum primes `≤ N` — the `N`-th partial sum of the
witness zeta series at `s = 0`. -/
noncomputable def spectrumPrimeCount (x : ℝ) (N : ℕ) : ℕ := (spectrumPrimeFinset x N).card

lemma mem_spectrumPrimeFinset_iff {x : ℝ} {p N : ℕ} :
    p ∈ spectrumPrimeFinset x N ↔ 1 ≤ p ∧ p ≤ N ∧ p ∈ primeSpectrumOfReal x := by
  simp only [spectrumPrimeFinset, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- `V` is nondecreasing in `N`. -/
lemma spectrumPrimeCount_mono {x : ℝ} {N N' : ℕ} (h : N ≤ N') :
    spectrumPrimeCount x N ≤ spectrumPrimeCount x N' := by
  apply Finset.card_le_card
  intro p hp
  rw [mem_spectrumPrimeFinset_iff] at hp ⊢
  exact ⟨hp.1, le_trans hp.2.1 h, hp.2.2⟩

/-- `W ≤ V`: every prime witnessed by the first `n` bits is a spectrum prime `≤ n`
(its witness `m` satisfies `p ≤ m ≤ n`). -/
lemma witnessCount_le_spectrumPrimeCount {x : ℝ} {n : ℕ} :
    spectrumWitnessCount x n ≤ spectrumPrimeCount x n := by
  apply Finset.card_le_card
  intro p hp
  rw [mem_spectrumWitnessFinset_iff] at hp
  obtain ⟨hpprime, m, hm1, hmN, hmS, hpdvd⟩ := hp
  rw [mem_spectrumPrimeFinset_iff]
  have hp_le_m : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
  refine ⟨hpprime.one_lt.le, le_trans hp_le_m hmN, ?_⟩
  simp only [primeSpectrumOfReal]
  rw [mem_primeDivisors_iff]
  exact ⟨hpprime, m, hmS, hpdvd⟩

/-! ## 2. Infinite spectrum ⟺ `V` unbounded -/

/-- **`V(x,·)` is unbounded iff the spectrum is infinite.** Together with
`partialSum_witnessZeta_zero` this says: the witness zeta series converges at
`s = 0` exactly when the spectrum is finite. -/
theorem infinite_spectrum_iff_unbounded_spectrumPrimeCount {x : ℝ} :
    (primeSpectrumOfReal x).Infinite ↔ ∀ N : ℕ, ∃ M : ℕ, N ≤ spectrumPrimeCount x M := by
  constructor
  · intro hinf N
    obtain ⟨t, ht_sub, ht_fin, ht_card⟩ := hinf.exists_subset_ncard_eq N
    letI := ht_fin.fintype
    let t' := ht_fin.toFinset
    set M := t'.sup id with hM_def
    have hsub : t' ⊆ spectrumPrimeFinset x M := by
      intro p hp
      have hp_t : p ∈ t := by simpa [t'] using hp
      rw [mem_spectrumPrimeFinset_iff]
      have hpSpec : p ∈ primeSpectrumOfReal x := ht_sub hp_t
      simp only [primeSpectrumOfReal] at hpSpec
      rw [mem_primeDivisors_iff] at hpSpec
      obtain ⟨hpprime, m, hmS, hpdvd⟩ := hpSpec
      have hp_le_M : p ≤ M := by
        have : p ≤ t'.sup id := Finset.le_sup (f := id) (by simpa [t'] using hp)
        simpa [hM_def] using this
      exact ⟨hpprime.one_lt.le, hp_le_M, by
        simp only [primeSpectrumOfReal]
        rw [mem_primeDivisors_iff]
        exact ⟨hpprime, m, hmS, hpdvd⟩⟩
    have hcard : t'.card ≤ spectrumPrimeCount x M := Finset.card_le_card hsub
    have ht'_card : t'.card = N := by
      dsimp [t']
      rw [← Set.ncard_eq_toFinset_card t ht_fin]
      exact ht_card
    refine ⟨M, ?_⟩
    rw [ht'_card] at hcard
    exact hcard
  · intro hunb hfin
    let K := hfin.toFinset.card
    obtain ⟨M, hM⟩ := hunb (K + 1)
    have hsub : spectrumPrimeFinset x M ⊆ hfin.toFinset := by
      intro p hp
      rw [Set.Finite.mem_toFinset]
      exact (mem_spectrumPrimeFinset_iff.mp hp).2.2
    have hcard : spectrumPrimeCount x M ≤ K := Finset.card_le_card hsub
    omega

/-! ## 3. The witness zeta function `G_x(s)` -/

/-- The zero-extended witness zeta term: `p^{-s}` if `p` is in the spectrum, else `0`. -/
noncomputable def witnessTerm (x : ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  if n ∈ primeSpectrumOfReal x then ((n : ℝ) ^ s)⁻¹ else 0

lemma witnessTerm_le_pSeries (x : ℝ) (s : ℝ) (n : ℕ) :
    witnessTerm x s n ≤ ((n : ℝ) ^ s)⁻¹ := by
  dsimp [witnessTerm]
  split
  · rfl
  · exact inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)

lemma witnessTerm_nonneg (x : ℝ) (s : ℝ) (n : ℕ) : 0 ≤ witnessTerm x s n := by
  dsimp [witnessTerm]
  split
  · exact inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)
  · rfl

/-- The witness zeta function `G_x(s) = Σ_{p ∈ spectrum(x)} p^{-s}`, as the tsum of
the zero-extended terms over `ℕ` (equal to the tsum over the spectrum subtype).
mathlib's `tsum` returns the junk value `0` when the series is not summable — use
`summable_witnessZeta` for `s > 1`, and `partialSum_witnessZeta_zero` for the
`s = 0` dictionary via partial sums. -/
noncomputable def witnessZeta (x : ℝ) (s : ℝ) : ℝ := ∑' n : ℕ, witnessTerm x s n

/-- **Convergence for `s > 1`**: the witness zeta series is summable, by domination
against the p-series `Σ n^{-s}`. -/
theorem summable_witnessZeta {x : ℝ} {s : ℝ} (hs : 1 < s) :
    Summable (witnessTerm x s) :=
  Summable.of_nonneg_of_le (witnessTerm_nonneg x s) (witnessTerm_le_pSeries x s)
    (Real.summable_nat_rpow_inv.mpr hs)

/-- The explicit bound: `G_x(s) ≤ Σ_n n^{-s}` for `s > 1` — the "residue" is finite. -/
theorem witnessZeta_le_pSeries {x : ℝ} {s : ℝ} (hs : 1 < s) :
    witnessZeta x s ≤ ∑' n : ℕ, ((n : ℝ) ^ s)⁻¹ := by
  rw [witnessZeta]
  exact (summable_witnessZeta hs).tsum_mono (Real.summable_nat_rpow_inv.mpr hs)
    (witnessTerm_le_pSeries x s)

/-- `G_x` equals the tsum over the spectrum subtype (the "series over witnessed
primes" reading). -/
theorem witnessZeta_eq_subtype_tsum (x : ℝ) (s : ℝ) :
    witnessZeta x s = ∑' p : {p : ℕ // p ∈ primeSpectrumOfReal x}, ((p.1 : ℝ) ^ s)⁻¹ := by
  rw [witnessZeta]
  -- tsum of the zero-extension over ℕ = tsum over the supporting subtype
  rw [_root_.tsum_subtype (primeSpectrumOfReal x) (fun n => ((n : ℝ) ^ s)⁻¹)]
  apply tsum_congr
  intro n
  dsimp [witnessTerm]
  by_cases h : n ∈ primeSpectrumOfReal x <;> simp [h]

/-! ## 4. The `s = 0` dictionary -/

/-- **At `s = 0` the Dirichlet partial sums of `G_x` are exactly `V(x,N)`**: each
term `p^0 = 1`, so the partial sum counts spectrum primes `≤ N`.  Hence `G_x`
converges at `s = 0` iff the spectrum is finite
(`infinite_spectrum_iff_unbounded_spectrumPrimeCount`). -/
theorem partialSum_witnessZeta_zero (x : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, witnessTerm x (0 : ℝ) n) = spectrumPrimeCount x N := by
  simp [witnessTerm, spectrumPrimeCount, spectrumPrimeFinset, Real.rpow_zero]

/-- **Wild conjecture (spectrum completeness)**: every prime divides some 1-bit
position of `x` — equivalently `G_x = P`, the prime zeta function. Finite
computational checks cover every prime `≤ 4,999,999` for both `e−2` and `π−3`
(`scripts/certify_spectrum.py`). A separate Lean certificate family contains
73 certificates for `e−2` and 13 for `π−3`, with largest witness positions 491
and 53 respectively (`KernelSpectrumCerts.lean`). If true, infinitude of the
spectrum follows immediately (`SpectrumComplete.infinite`). -/
def SpectrumComplete (x : ℝ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∈ primeSpectrumOfReal x

/-- If the wild conjecture holds, the spectrum is infinite: it contains all primes. -/
lemma SpectrumComplete.infinite {x : ℝ} (h : SpectrumComplete x) :
    (primeSpectrumOfReal x).Infinite :=
  Set.Infinite.mono (fun p hp => h p hp) Nat.infinite_setOfPred_prime

end WitnessZeta
