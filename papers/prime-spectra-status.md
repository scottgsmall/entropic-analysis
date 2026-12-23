# Prime Spectra of e and π: Formal Results and Open Status

**Scott G. Small**  
Curated status paper prepared with **Mistral Vibe**, Mistral AI.

## 1. Open problem

For `x ∈ (0,1)`, let `natSetOfReal x` be the positions of 1-bits in its binary
expansion and define:

```text
primeSpectrumOfReal x = {p prime | ∃ m ∈ natSetOfReal x, p ∣ m}.
```

**Is `primeSpectrumOfReal (e − 2)` infinite? Is `primeSpectrumOfReal (π − 3)`
infinite?**

Both general statements remain **[Open]**. Finite Lean certificates and large
computations are evidence about finite prefixes, not proofs of either statement.

## 2. Formal reductions

| Result | Status | Lean location |
|---|---|---|
| Finite spectrum bounds the reciprocal sum of nat-set elements; divergence implies infinitude | **[Formal]** | `SpectrumReduction.lean` |
| A run of `L` consecutive 1-bits puts every prime `p ≤ L` in the spectrum | **[Formal]** | `SpectrumRuns.lean` |
| Unbounded one-runs imply a full, hence infinite, spectrum | **[Formal]** | `SpectrumRuns.lean` |
| Infinite spectrum iff witness counts are unbounded | **[Formal]** | `SpectrumWitness.lean` |
| Witness-zeta partial sums at `s = 0` count spectrum primes | **[Formal]** | `WitnessZeta.lean` |
| Finite spectrum iff prime-reveal plateaus, for `x ≤ 1` | **[Formal]** | `PlateauDichotomy.lean` |
| Smooth-set reformulation of infinitude | **[Formal]** | `PrimeSpectrumStability.lean` |

These are reductions and finite-witness theorems. They do not discharge the
remaining digit-specific hypothesis for e or π.

## 3. Lean certificates

`KernelSpectrumCerts.lean` contains **86 Lean-checked finite certificates**.
They use `native_decide`; see `docs/axiom-audit.md` for the trust assumptions:

- 73 primes for e−2, with capstone `witnessCount_eMinusTwo_ge_73`;
- 13 primes for π−3, with capstone `witnessCount_piMinusThree_ge_13`.

**[Formal]** These prove exactly the stated finite memberships and witness-count
bounds. They do not prove infinitude.

`KernelRepresentativeCerts.lean` separately contains **12 small kernel-checked
representatives**. Their side conditions use `decide +kernel` or `norm_num`, and
every audited theorem reports only `propext`, `Classical.choice`, and
`Quot.sound`, with no generated native axioms. These representatives complement,
rather than replace, the larger native-checking certificate family.

A separate certificate family is recorded in `results/pmh_verified_primes.txt`:
**550 unique PMH witness records**, with primes from 2 through 3989. The associated
`PrimeMultiples*.lean` modules contain 595 entries because 45 verification entries
are repeated. `scripts/verify_pmh_data.py` checks set equality and recomputes all
550 exact witness conditions.

## 4. Computational evidence

The included `spectrum_certification_e2.txt` and
`spectrum_certification_pi.txt` report witnesses for every prime through
**4,999,999** in the analyzed expansions.

**[Computational]** This is a finite computation over generated bit files. It is
not a Lean proof for all those primes and not a proof for unbounded primes.

The large binaries are excluded from Git. `docs/reproducing-bits.md` gives the
regeneration code and expected SHA-256 checksums:

- e−2: first `2^31` positions plus 64 guard bits;
- π−3: first `2^30` positions plus 64 guard bits.

Byte-for-byte regeneration establishes reproducibility, not independent
correctness of every bit. Separate MPFR directed-rounding checks use `exp` for
e−2 and classic Machin for π−3; both pin the first `2^24` bits. These are
prefix results with an explicit MPFR trust base, not full-file verification.
The verifier fails closed on prefix, layout, cross-file, and helper-test
failures. See `docs/reproducing-bits.md` and
`results/independent_prefix_verification_2pow24.txt`.

## 5. Negative results and corrections

- **Extropy vacuity:** under `realMeasure`, prime-reveal extropy is `⊤` whenever
  the spectrum is nonempty and `n ≥ 1`. It cannot distinguish finite from
  infinite spectra. **[Formal]**
- **Maximum-value gap:** the earlier “complete proof” argument fails at position
  `n = 1`, which has no prime factors. `PrimeSpectrumMaximumValue.lean` proves
  the coprime-sum lemma and documents the gap. **[Formal] / [Corrected]**
- **Residue-attack limitations:** the witness-zeta dictionary is formal, but
  Pólya–Carlson obstructs the proposed power-series continuation. **[Formal] /
  [Known]**
- **Unbounded-growth conjecture:** positive-PMF extropy is bounded; plateau is
  the relevant signal. **[Formal] / [Corrected]**

See `docs/negative-results/` for precise statements and hypotheses.

## 6. Reproduction

```bash
lake build HolarchicAnalysis
python3 scripts/check_open_axiom_split.py
lake build HolarchicAnalysis.OpenProblems HolarchicAnalysis.KernelRepresentativeCerts
lake env lean scripts/AuditOpenProblems.lean
lake env lean scripts/AuditKernelRepresentative.lean
```

The default root contains no axiom declarations; the two open assumptions are
opt-in through `OpenProblems.lean`. Follow `docs/reproducing-bits.md` before
running scripts that require the large expansions. No general infinitude claim
should be inferred from a successful build or finite computation.
