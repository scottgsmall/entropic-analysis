import HolarchicAnalysis

/-!
# Axiom dependency audit

Run from the repository root:

```bash
lake env lean scripts/Audit.lean
```

The output is summarized in `docs/axiom-audit.md`. Standard Lean logical axioms
and generated `native_decide` axioms are reported explicitly by `#print axioms`.
-/

#print axioms Entropy.Theory.intropy_plus_extropy_equals_entropy
#print axioms RealEntropy.extropy_le_of_refines
#print axioms AtomicEntropy.extropy_ne_top_of_positive_pmf
#print axioms BitMeasure.extropy_primeReveal_eq_top
#print axioms PlateauDichotomy.primeReveal_plateau_iff_finite_spectrum
#print axioms PrimeSpectrumStability.infinite_primeDivisors_iff_not_subset_smooth
#print axioms SpectrumReduction.infinite_spectrum_of_unbounded_reciprocal_sums
#print axioms SpectrumReduction.infinite_spectrum_of_unbounded_bit_reciprocal_sums
#print axioms SpectrumRuns.primes_le_run_mem_spectrum
#print axioms SpectrumRuns.infinite_spectrum_of_unbounded_one_runs
#print axioms SpectrumWitness.infinite_spectrum_iff_unbounded_witnessCount
#print axioms WitnessZeta.infinite_spectrum_iff_unbounded_spectrumPrimeCount
#print axioms KernelSpectrumCerts.witnessCount_eMinusTwo_ge_73
#print axioms KernelSpectrumCerts.witnessCount_piMinusThree_ge_13
#print axioms PrimeSpectrumMaximumValue.coprimeSum_gt_half
#print axioms EntropyAI.mutualInformation_comp_injective
#print axioms EntropyAI.expectedExtropy_eq_shannonEntropy
#print axioms RealEntropy.primeSpectrumOfReal_liouville_infinite
#print axioms HolarchicNatSet.Theory.piNatSetPrimeDivisorsInfinite
#print axioms HolarchicNatSet.Theory.eNatSet_superpolynomial_of_factorial
#print axioms HolarchicNatSet.Theory.eNatSetPrimeDivisorsInfinite
#print axioms bit3_eMinusTwo_eq_one
#print axioms TopBitsNumStructure.odd_to_even_formula_verified
#print axioms TopBitsNumStructure.even_to_even_formula_verified
#print axioms TopBitsNumVerification.topBitsNum_invariant_verified
#print axioms TopBitsNumVerification.popcount_lower_bound_verified
#print axioms PrimeMultiplesCommon.pmh_mem_primeSpectrumOfReal_of_mem
#print axioms PrimeMultiplesVerification.pmh_all_verified
#print axioms PrimeMultiplesExtended.pmh_all_verified
#print axioms PrimeMultiplesBatch2.pmh_all_verified
#print axioms PrimeMultiplesBatch3.pmh_all_verified
#print axioms PrimeMultiplesBatch4.pmh_all_verified
#print axioms PrimeMultiplesBatch5.pmh_all_verified
#print axioms PrimeMultiplesBatch6.pmh_all_verified
#print axioms PrimeMultiplesBatch7.pmh_all_verified
#print axioms PrimeMultiplesBatch8.pmh_all_verified
#print axioms PrimeMultiplesBatch9.pmh_all_verified
