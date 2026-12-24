# Reproducing the Included Analyses

First complete `docs/reproducing-bits.md`, including its Python setup and input
checks. All commands below run from the repository root. Large prime searches can require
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

## Distributed assignment and measure-space design

```bash
lake build HolarchicAnalysis.DistributedAssignmentExample
scripts/.venv/bin/python scripts/distributed_assignment_example.py
scripts/.venv/bin/python scripts/test_distributed_assignment_simulator.py
scripts/.venv/bin/python scripts/distributed_assignment_simulator.py
lake env lean scripts/AuditDistributedAssignment.lean
```

The numerical example independently checks the exact two-task Lean results. The
simulator's 15 tests and four deterministic scenarios use 32 batches of 20,000
tasks with seed `20261224`; its controllers are heuristics, and included
simulated-run costs exclude calibration and offline optimization. The companion
`papers/measure-space-design.md` gives mathematical proofs for finite static
models, not Lean theorems or a deployable dynamic optimizer.

## Axiom audit

```bash
lake env lean scripts/Audit.lean
lake env lean scripts/AuditDistributedAssignment.lean
```

See `docs/axiom-audit.md` for the interpretation of standard logical axioms,
`native_decide` axioms, and the two explicit open axioms.

## Open-problem boundary

```bash
python3 scripts/check_open_axiom_split.py
lake build HolarchicAnalysis.OpenProblems
lake env lean scripts/AuditOpenProblems.lean
```

The default root contains no axiom declarations. The two open assumptions and
their dependent capstones are available only through the opt-in module.

## Kernel-checked representative certificates

```bash
lake build HolarchicAnalysis.KernelRepresentativeCerts
lake env lean scripts/AuditKernelRepresentative.lean
```

These 12 small representatives use `decide +kernel` or `norm_num`; their audit
shows no generated `native_decide` axioms. Larger generated certificates remain
separate and retain their disclosed native trust assumptions.

## Independent bit prefixes

See `docs/reproducing-bits.md` for the trust boundaries and commands. The short
form is:

```bash
scripts/.venv/bin/python scripts/verify_independent_prefixes.py \
  --max-bit 20 --with-tests
```

This is an independent prefix check, not full-file verification. The command
fails closed on prefix, layout, cross-file, or helper-test failures and records
an explicit overall verdict.

## Held-out AI utility harness

```bash
lake build HolarchicAnalysis.EntropyAIUtility
python3 -m unittest scripts/test_ai_heldout_benchmark.py
scripts/.venv/bin/python scripts/ai_heldout_benchmark.py \
  --out results/ai_heldout_benchmark.txt
```

The built-in arithmetic data is a smoke test only. The command exits nonzero if
any inline self-check fails. Utility weights must be finite and nonnegative,
with a positive finite denominator on every scored split. Real evaluation
requires an external JSONL dataset via `--dataset`; logical operation counts are
not hardware measurements. External reports omit local dataset paths and
filenames but can contain dataset-derived label names, so review them before
publication.
