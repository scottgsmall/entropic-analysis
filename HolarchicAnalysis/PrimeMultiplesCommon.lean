/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small; Mistral Vibe, Mistral AI
-/

import Mathlib.Tactic.NormNum
import HolarchicAnalysis.Basic
import HolarchicAnalysis.HolarchicNatSetDefs
import HolarchicAnalysis.HolarchicNatSetTheory
import HolarchicAnalysis.PrimeSpectrumStability

/-!
# Prime Multiples Hypothesis: Shared Verification Subroutines

Every `PrimeMultiples*` batch file follows one logical pattern: a list of
witness triples `(p, k, N)` is checked by exact integer arithmetic
(`native_decide`), and each valid witness is lifted to a 1-bit of `e-2` at
position `k*p`.  That logic is factored out here, once, into small subroutines
so that batch files contain only **data** plus one `native_decide` call per
data group:

| Subroutine | Meaning |
|---|---|
| `pmhWitnessValid p k N` | the integer witness condition (a `Bool`) |
| `pmhWitnessValid_iff` | unpacks the condition into five conjuncts |
| `pmh_bit_of_valid` | valid witness ⟹ `bitR (k*p) (e-2) = 1` |
| `pmh_spectrum_of_valid` | valid witness ⟹ `p` is in the prime spectrum of `e-2` |
| `pmh_bit_of_mem` | batch lift of `pmh_bit_of_valid` over a whole list |
| `pmh_spectrum_of_mem` | batch lift of `pmh_spectrum_of_valid` over a whole list |

## The witness condition

A triple `(p, k, N)` certifies that bit `k*p` of `e-2` is 1 when:

1. `p` is prime, `k ≥ 1`, `N ≥ 2`, and `k*p ≤ v₂(N!)` — the position lies in
   the region where the partial sum `A_N/N!` provably agrees with `e-2`
   (theorem `bitR_eMinusTwo_eq_bitR_partialSum`), and
2. `((A_N · 2^{k*p}) / N!) % 2 = 1` — the bit of `A_N/N!` at that position
   is 1 (modular form `bitR_div_eq_mod_two`).

Here `A_N = factorialPartialSumNum N` is evaluated through the equivalent
linear recurrence `fastPartialSumNum` (`A₂ = 1`, `A_{N+1} = (N+1)·A_N + 1`),
which is provably equal (`fastPartialSumNum_eq`) but roughly 1000× faster
under `native_decide` at large `N`: the direct definition recomputes `N!`
once per summand, giving quadratic cost.
-/

namespace PrimeMultiplesCommon

open HolarchicNatSet.Defs
open HolarchicNatSet.Theory
open PrimeSpectrumStability

/-! ## 1. Fast evaluation of the partial-sum numerator `A_N` -/

/-- Linear-recurrence form of the factorial partial-sum numerator `A_N`:
`A₀ = A₁ = 0`, `A₂ = 1`, and `A_{N+1} = (N+1)·A_N + 1` for `N ≥ 2`.
Provably equal to `factorialPartialSumNum N` (theorem `fastPartialSumNum_eq`),
but evaluates in `O(N)` small steps instead of `O(N)` factorial computations. -/
def fastPartialSumNum : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | N+3 => (N+3) * fastPartialSumNum (N+2) + 1

/-- `fastPartialSumNum` coincides with `factorialPartialSumNum` everywhere.
Proof: both satisfy the same recurrence `factorialPartialSumNum_succ`. -/
theorem fastPartialSumNum_eq (N : ℕ) : fastPartialSumNum N = factorialPartialSumNum N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    match N with
    | 0 => simp [fastPartialSumNum, factorialPartialSumNum]
    | 1 => simp [fastPartialSumNum, factorialPartialSumNum]
    | 2 => simp [fastPartialSumNum, factorialPartialSumNum]
    | N+3 =>
      rw [fastPartialSumNum, factorialPartialSumNum_succ (N+2) (by omega),
        ih (N+2) (by omega)]

/-! ## 2. The witness condition -/

/-- **Witness condition** for the Prime Multiples Hypothesis at prime `p`:
the multiple `k*p` lies in the proven bit-agreement region `k*p ≤ v₂(N!)`,
and the bit of `A_N/N!` at that position is 1 (checked by exact integer
arithmetic). -/
def pmhWitnessValid (p k N : ℕ) : Bool :=
  Nat.Prime p && (1 ≤ k) && (2 ≤ N) && (k * p ≤ v2fact N) &&
    (((fastPartialSumNum N * 2 ^ (k * p)) / Nat.factorial N) % 2 == 1)

/-- Tuple form of `pmhWitnessValid`, for use with `List.all`. -/
def pmhEntryValid (entry : ℕ × ℕ × ℕ) : Bool :=
  pmhWitnessValid entry.1 entry.2.1 entry.2.2

/-- Unpack the witness condition into its five conjuncts. -/
lemma pmhWitnessValid_iff {p k N : ℕ} :
    pmhWitnessValid p k N ↔
      Nat.Prime p ∧ 1 ≤ k ∧ 2 ≤ N ∧ k * p ≤ v2fact N ∧
        ((fastPartialSumNum N * 2 ^ (k * p)) / Nat.factorial N) % 2 = 1 := by
  unfold pmhWitnessValid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-! ## 3. Lifting a single witness -/

/-- **Bit lift:** a valid witness `(p, k, N)` proves `bitR (k*p) (e-2) = 1`.
The proof chains three established theorems:
bits of `e-2` agree with bits of `A_N/N!` up to `v₂(N!)`; the bit of a
quotient is the mod-2 residue of `(A_N · 2^{k*p}) / N!`; and the witness
certifies that residue is 1. -/
theorem pmh_bit_of_valid {p k N : ℕ} (h : pmhWitnessValid p k N) :
    bitR (k * p) (Real.exp 1 - 2) = 1 := by
  rcases pmhWitnessValid_iff.mp h with ⟨hp_prime, hk_ge_1, hN2, hrange, hbit⟩
  -- the position k*p lies in the proven agreement region
  have hv2eq : v2fact N = padicValNat 2 (Nat.factorial N) := v2fact_eq_padicValNat N
  rw [hv2eq] at hrange
  have hkpos : 1 ≤ k * p := by
    have hp_gt_1 : 1 < p := Nat.Prime.one_lt hp_prime
    nlinarith
  -- Step 1: bit k*p of e-2 equals bit k*p of the partial sum A_N/N!
  have h1 : bitR (k * p) (Real.exp 1 - 2)
      = bitR (k * p) ((factorialPartialSumNum N : ℝ) / (Nat.factorial N : ℝ)) :=
    bitR_eMinusTwo_eq_bitR_partialSum hN2 hkpos hrange
  -- Step 2: A_N may be evaluated through the fast recurrence
  have h2 : bitR (k * p) ((factorialPartialSumNum N : ℝ) / (Nat.factorial N : ℝ))
      = bitR (k * p) ((fastPartialSumNum N : ℝ) / (Nat.factorial N : ℝ)) := by
    rw [← fastPartialSumNum_eq N]
  -- Step 3: modular form — the bit is the mod-2 residue of (A_N · 2^(k*p)) / N!
  have h3 : bitR (k * p) ((fastPartialSumNum N : ℝ) / (Nat.factorial N : ℝ))
      = (((fastPartialSumNum N * 2 ^ (k * p)) / Nat.factorial N) % 2 : ℤ) :=
    bitR_div_eq_mod_two (Nat.factorial_pos N) hkpos
  -- Step 4: the witness certifies that this residue is 1
  have h4 : (((fastPartialSumNum N * 2 ^ (k * p)) / Nat.factorial N) % 2 : ℤ) = (1 : ℤ) := by
    exact_mod_cast hbit
  rw [h1, h2, h3, h4]

/-- **Spectrum lift:** a valid witness `(p, k, N)` puts `p` in the prime
spectrum of `e-2`, since the multiple `k*p` is a 1-bit position. -/
theorem pmh_spectrum_of_valid {p k N : ℕ} (h : pmhWitnessValid p k N) :
    Nat.Prime p ∧ ∃ n, p ∣ n ∧ bitR n (Real.exp 1 - 2) = 1 := by
  rcases pmhWitnessValid_iff.mp h with ⟨hp_prime, _, _, _, _⟩
  exact ⟨hp_prime, k * p, ⟨k, mul_comm _ _⟩, pmh_bit_of_valid h⟩

/-- **Spectrum lift into the lazy encoding:** a valid witness `(p, k, N)` puts
`p` in `primeSpectrumOfReal (e−2)` — the prime spectrum defined via the lazy
nat set in `RealEntropy`. This closes the gap between the bitR-based
certificates above and the entropy-framework spectrum (via
`RealEntropy.primeSpectrumOfReal_eMinusTwo_eq`). -/
theorem pmh_mem_primeSpectrumOfReal_of_valid {p k N : ℕ} (h : pmhWitnessValid p k N) :
    p ∈ RealEntropy.primeSpectrumOfReal (Real.exp 1 - 2) := by
  rcases pmhWitnessValid_iff.mp h with ⟨hp_prime, hk_ge_1, hN2, hrange, hbit⟩
  rw [RealEntropy.primeSpectrumOfReal_eMinusTwo_eq]
  rw [eNatSetPrimeDivisors, mem_primeDivisors_iff]
  refine ⟨hp_prime, k * p, ?_, ⟨k, mul_comm _ _⟩⟩
  simp only [eNatSet, Set.mem_ofPred_eq]
  refine ⟨?_, pmh_bit_of_valid h⟩
  have hp_pos : 0 < p := Nat.Prime.pos hp_prime
  nlinarith

/-! ## 4. Batch lifts over a whole witness list -/

/-- **Batch bit lift:** if every entry of `L` is a valid witness, then any
member `(p, k, N)` yields a 1-bit of `e-2` at position `k*p`. -/
theorem pmh_bit_of_mem {L : List (ℕ × ℕ × ℕ)} (hAll : L.all pmhEntryValid = true)
    {p k N : ℕ} (hmem : (p, k, N) ∈ L) : bitR (k * p) (Real.exp 1 - 2) = 1 :=
  pmh_bit_of_valid ((List.all_eq_true.mp hAll) (p, k, N) hmem)

/-- **Batch spectrum lift:** if every entry of `L` is a valid witness, then
any member `(p, k, N)` puts `p` in the prime spectrum of `e-2`. -/
theorem pmh_spectrum_of_mem {L : List (ℕ × ℕ × ℕ)} (hAll : L.all pmhEntryValid = true)
    {p k N : ℕ} (hmem : (p, k, N) ∈ L) :
    Nat.Prime p ∧ ∃ n, p ∣ n ∧ bitR n (Real.exp 1 - 2) = 1 :=
  pmh_spectrum_of_valid ((List.all_eq_true.mp hAll) (p, k, N) hmem)

/-- **Batch spectrum lift into the lazy encoding:** every valid witness in the
list puts its prime in `primeSpectrumOfReal (e−2)`. -/
theorem pmh_mem_primeSpectrumOfReal_of_mem {L : List (ℕ × ℕ × ℕ)}
    (hAll : L.all pmhEntryValid = true) {p k N : ℕ} (hmem : (p, k, N) ∈ L) :
    p ∈ RealEntropy.primeSpectrumOfReal (Real.exp 1 - 2) :=
  pmh_mem_primeSpectrumOfReal_of_valid ((List.all_eq_true.mp hAll) (p, k, N) hmem)

/-! ## 5. Sanity checks -/

-- Computational cross-check: the fast recurrence agrees with the direct
-- definition on small N (the general proof is `fastPartialSumNum_eq`).
set_option linter.style.native false in
set_option maxHeartbeats 4000000 in
-- Raised heartbeat limit for the computational cross-check over N ≤ 200
example : ∀ N ∈ Finset.Icc 0 200, fastPartialSumNum N = factorialPartialSumNum N := by
  native_decide

-- Negative control: a non-prime must fail the witness condition.
set_option linter.style.native false in
example : pmhWitnessValid 4 1 10 = false := by
  native_decide

end PrimeMultiplesCommon
