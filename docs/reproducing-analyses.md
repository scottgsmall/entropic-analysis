# Reproducing the Included Analyses

First complete `docs/reproducing-bits.md` and the Python setup in `README.md`.
All commands below run from the repository root. Large prime searches can require
substantial memory.

## Spectrum certification

```bash
scripts/.venv/bin/python scripts/certify_spectrum.py
```

This removes the 64 guard bits before analysis and writes
`results/spectrum_certification_e2.txt` and
`results/spectrum_certification_pi.txt`.

Verify the 550 unique PMH records against all Lean data blocks and recompute
every exact witness condition:

```bash
python3 scripts/verify_pmh_data.py
```

Regenerate the separate `KernelSpectrumCerts.lean` certificate family, then
rebuild Lean:

```bash
scripts/.venv/bin/python scripts/gen_kernel_certs.py
lake build HolarchicAnalysis
```

The generator rewrites `HolarchicAnalysis/KernelSpectrumCerts.lean` and uses
`native_decide`; see `docs/axiom-audit.md`.

## Large PMH and gap analyses

```bash
scripts/.venv/bin/python scripts/mine_e2_bits.py \
  --bits results/e2_bits_2pow31.bin \
  --pmh-max-p 100000000 --pmh-max-k 1000 \
  --v2-max-n 10000000 --gap-prefix-bits 0 \
  --out results/bitstring_analysis_e2_2pow31.txt

scripts/.venv/bin/python scripts/mine_e2_bits.py \
  --bits results/pi_bits_2pow30.bin \
  --mersenne-results '' --pmh-results '' \
  --pmh-max-p 100000000 --pmh-max-k 1000 \
  --v2-max-n 10000000 --gap-prefix-bits 1073741824 \
  --out results/bitstring_analysis_pi.txt
```

The density line in the e−2 output intentionally reports the first `2^30`
positions, matching the included output; witness searches use all `2^31`
positions after guard removal.

## Witness curve and zeta probes

```bash
scripts/.venv/bin/python scripts/witness_count_curve.py
scripts/.venv/bin/python scripts/witness_zeta_probe.py
```

These are finite numerical probes, not proofs of analytic continuation or
infinitude.

## Prime-position statistics

```bash
scripts/.venv/bin/python scripts/prime_position_bits.py \
  > results/prime_position_bits.txt
```

This sieve covers all primes through the analyzed bit positions and can require
substantial memory.

## AI efficiency cross-check

```bash
scripts/.venv/bin/python scripts/ai_entropy_toy_model.py
```

## Axiom audit

```bash
lake env lean scripts/Audit.lean
```

See `docs/axiom-audit.md` for the interpretation of standard logical axioms,
`native_decide` axioms, and the two explicit open axioms.
