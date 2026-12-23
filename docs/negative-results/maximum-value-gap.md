# Correction: The Maximum-Value “Complete Proof” Has a Gap

**Status: [Corrected]; supporting lemmas [Formal]**

An earlier draft argued that a finite spectrum would force every position coprime
to the product `M` of the spectrum primes to be a 0-bit, then derived a
contradiction from `S(M) > 1/2`.

The error is at **position `n = 1`**. It has no prime factors, so it witnesses no
spectrum prime and may be a 1-bit even when the spectrum is finite. The claimed
upper bound therefore fails.

There is also a direct counterexample to the draft's general assertion for every
`x > 1/2`: `x = 3/4` has binary 1-bit positions `{1,2}`, hence prime spectrum
`{2}`, which is finite.

## What is formally proved

`PrimeSpectrumMaximumValue.lean` contains Lean-checked proofs of:

- `coprimeSum_gt_half`: the coprime sum exceeds `1/2`;
- `e_minus_two_gt_half`: `e − 2 > 1/2`;
- `bitR_one_e_minus_two`: the first binary digit of e−2 is 1.

The module documentation explains why these facts do not close the argument.
The misleading “complete proof” document and its associated script are excluded
from this public edition. Infinitude for e and π remains **[Open]**.
