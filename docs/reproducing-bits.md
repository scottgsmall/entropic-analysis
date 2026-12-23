# Reproducing the Large Bit Expansions

The binary files are deliberately excluded from Git. This page gives the code,
commands, and expected checksums needed to regenerate them.

## File meaning

Each file stores a nonnegative fixed-point integer `W = floor(2^Q x)` as
big-endian bytes, with 64 guard bits:

- `e2_bits_2pow31.bin`: `x = e − 2`, `Q = 2^31 + 64` bits (about 256 MiB).
- `pi_bits_2pow30.bin`: `x = π − 3`, `Q = 2^30 + 64` bits (about 128 MiB).

After `numpy.unpackbits`, bit position `m` (1-indexed) is `bits[m - 1]` for
`m ≤ 2^K`; the remaining bits are guards.

## Setup

```bash
python3 -m venv scripts/.venv
scripts/.venv/bin/pip install -r scripts/requirements.txt
```

The full computations require substantial memory and time. Runtime is
hardware-dependent; use the smaller validation runs first if desired.

## Regenerate e−2

```bash
scripts/.venv/bin/python scripts/compute_mersenne_bits.py \
  --max-k 31 \
  --save-bits results/e2_bits_2pow31.bin \
  --out results/mersenne_bits.txt
```

This uses binary splitting on the factorial series, exact guard-bit reasoning,
and independent Mersenne-position checks. A quick validation uses `--max-k 21`
and a temporary output path.

Expected SHA-256:

```text
4bbf7f167d2c706cc4bd7f3e92fffc0d73069bcbae7e203180a83edc8ff3cea8
```

## Regenerate π−3

```bash
scripts/.venv/bin/python scripts/compute_pi_bits.py \
  --max-bit 30 \
  --out results/pi_bits_2pow30.bin
```

This uses the Hwang Chien-Lih formula, exact alternating-series bounds, binary
splitting, a guard-bit interval check, and a 256-bit classic-Machin reference.
The full-prefix argument relies on the stated Hwang identity and those exact
bounds; the short Machin comparison is not a full-length independent check.
A quick validation uses `--max-bit 20` and a temporary output path.

Expected SHA-256:

```text
6844f055cc3210451216eba15e456ab940b5b5a47b08cb42e7e891bc2ea7a7f8
```

## Verify

```bash
shasum -a 256 results/e2_bits_2pow31.bin results/pi_bits_2pow30.bin
```

The hashes must match the values above. During publication preparation, both
regenerations were verified byte-for-byte against the source artifacts. This
establishes deterministic reproducibility, **not independent correctness of
every bit**. The regeneration record is in `PROVENANCE.md`.

## Independent prefix verification

`scripts/verify_independent_prefixes.py` uses a separate trust base and different
algorithms: MPFR `exp` for e−2 and classic Machin for π−3, with directed
rounding. Exact rational/integer conversion happens only after the enclosure;
nested floors then compare the claimed prefix. MPFR correct rounding is trusted,
and the check covers only the stated prefix.

```bash
scripts/.venv/bin/python scripts/test_verify_independent_prefixes.py
scripts/.venv/bin/python scripts/verify_independent_prefixes.py \
  --max-bit 20 --with-tests
```

The routine report is `results/independent_prefix_verification.txt`. It pins the
first `2^20` bits of both current artifacts and records the complete sanitized
command, including `--with-tests`. The larger report
`results/independent_prefix_verification_2pow24.txt` also passed, pinning the
first `2^24` bits of both. To repeat that larger run:

```bash
scripts/.venv/bin/python scripts/verify_independent_prefixes.py \
  --max-bit 24 --out results/independent_prefix_verification_2pow24.txt
```

The installed gmpy2 2.3.2 has a large-`mpq` floor counterexample. The verifier
therefore uses exact numerator/denominator integer division, with regression
tests that remain valid on versions where that external bug is fixed. Neither
prefix report verifies bits beyond its stated `N`; byte-for-byte regeneration
and independent prefix verification are complementary, different evidence.

The verifier fails closed: a non-`PASS` prefix, expected-file-layout mismatch,
cross-file difference, failed helper test, or empty target set produces a
nonzero exit and an `overall verdict: FAIL` report. Local input/output paths are
reduced to basenames in the recorded command and report, including OS error
details on failed runs.
