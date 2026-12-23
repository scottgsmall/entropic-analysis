#!/usr/bin/env python3
"""Vectorized analysis of the saved binary expansion of e-2 (NumPy).

Reads `results/e2_bits_2pow31.bin` — the first 2^31 + 64 bits of e-2 computed
rigorously by `compute_mersenne_bits.py` — and answers research questions with
array operations instead of Python loops:

1. **Cross-check** the Mersenne-position bits (k = 1..31) against
   `results/mersenne_bits.txt` — an independent verification of the gmpy2
   computation via a completely different code path.
2. **PMH witness search at scale**: for every prime p <= P_max, find the
   minimal k with bit(k*p) = 1, using vectorized gathers. Cross-checks
   p <= 4000 against `results/pmh_verified_primes.txt`.
3. **v2(N!) position statistics**: finite-prefix 1-bit density at positions
   v2(N!) = N - popcount(N) for N <= N_max (Legendre's formula, vectorized
   with `np.bitwise_count`). This does not prove positive density.
4. **Gap statistics** of 1-bit positions on an optional prefix.
5. **Overall density** re-computation on the first 2^30 positions.

Bit layout: the file stores W = floor(2^Q (e-2)) as big-endian bytes,
Q = 2^31 + 64. After `np.unpackbits`, bit m of e-2 (1-indexed, value 2^-m)
is `b[m - 1]` (verified against the Mersenne table on load).

Usage:
    scripts/.venv/bin/python scripts/mine_e2_bits.py \
        --pmh-max-p 10000000 --v2-max-n 10000000
"""

import argparse
import time

import numpy as np


def load_bits(path):
    """Load the packed expansion; returns uint8 array b with b[m-1] = bit m."""
    raw = np.fromfile(path, dtype=np.uint8)
    b = np.unpackbits(raw)  # big-endian within each byte: b[0] = MSB of W
    return b


def primes_up_to(n):
    """Vectorized Eratosthenes sieve: returns int64 array of primes <= n."""
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = False  # vectorized marking
    return np.flatnonzero(sieve).astype(np.int64)


def cross_check_mersenne(b, path, emit):
    """Verify all Mersenne-position bits against a gmpy2 results file.
    Skipped when path is empty (e.g. when mining a different number than e-2)."""
    if not path:
        emit("[1] Mersenne cross-check: skipped (no reference file)")
        return True
    expected = {}
    with open(path) as f:
        for line in f:
            if line.startswith("#"):
                continue
            parts = line.split()
            if len(parts) >= 3:
                k, _pos, bit = int(parts[0]), int(parts[1]), int(parts[2])
                expected[k] = bit
    bad = [(k, int(b[(1 << k) - 2]), bit) for k, bit in expected.items()
           if int(b[(1 << k) - 2]) != bit]
    emit(f"[1] Mersenne cross-check: {len(expected) - len(bad)}/{len(expected)} "
         f"bits agree with compute_mersenne_bits.py"
         + ("" if not bad else f"  MISMATCHES: {bad}"))
    return not bad


def pmh_witness_search(b, primes, max_k, max_pos=None):
    """Minimal k with bit(k*p) = 1 for each prime, via vectorized gathers.

    Returns (witness_k array, found mask). Positions are 1-indexed:
    bit at position m is b[m-1]; only positions m <= len(b) are available.
    """
    if max_pos is None:
        max_pos = len(b)
    found = np.zeros(primes.shape, dtype=bool)
    witness = np.zeros(primes.shape, dtype=np.int64)
    for k in range(1, max_k + 1):
        pos = k * primes
        todo = (~found) & (pos <= max_pos)
        if not todo.any():
            break
        idx = np.flatnonzero(todo)
        hits = idx[b[pos[idx] - 1] == 1]
        found[hits] = True
        witness[hits] = k
    return witness, found


def cross_check_pmh(b, witness, found, primes, path, emit, p_limit=4000):
    """Compare minimal-k witnesses for p <= p_limit with recorded triples.
    Skipped when path is empty (e.g. mining a different number than e-2)."""
    if not path:
        emit("[2] PMH cross-check: skipped (no reference file)")
        return
    recorded = {}
    with open(path) as f:
        for line in f:
            p, k, _N = map(int, line.split())
            recorded[p] = k
    idx = np.flatnonzero(primes <= p_limit)
    agree = sum(1 for i in idx if found[i] and witness[i] == recorded.get(int(primes[i])))
    disagree = [(int(primes[i]), int(witness[i]), recorded.get(int(primes[i])))
                for i in idx
                if found[i] and witness[i] != recorded.get(int(primes[i]))]
    missing = [int(primes[i]) for i in idx if not found[i]]
    emit(f"[2] PMH cross-check (p <= {p_limit}): {agree}/{len(idx)} minimal-k "
         f"witnesses match results/pmh_verified_primes.txt"
         + (f"; {len(disagree)} differ (e.g. {disagree[:5]})" if disagree else "")
         + (f"; {len(missing)} not found within k <= max_k" if missing else ""))
    return witness, found


def v2_factorial_stats(b, n_max, emit):
    """1-bit density at positions v2(N!) = N - popcount(N), N = 2..n_max."""
    N = np.arange(2, n_max + 1, dtype=np.uint64)
    v2 = N - np.bitwise_count(N)          # Legendre: v2(N!) = N - s2(N)
    pos = v2.astype(np.int64)
    valid = pos >= 1
    bits = b[pos[valid] - 1]
    density = bits.mean()
    emit(f"[3] v2(N!) positions, N = 2..{n_max:,}: {valid.sum():,} positions, "
         f"1-bit density = {density:.4%}")
    return density


def gap_stats(b, prefix_bits, emit):
    """Gap statistics of 1-bit positions within the first prefix_bits."""
    ones = np.flatnonzero(b[:prefix_bits]) + 1   # 1-indexed positions
    gaps = np.diff(ones)
    emit(f"[4] Gap statistics, first {prefix_bits:,} positions "
         f"({len(ones):,} one-bits):")
    emit(f"    max gap = {gaps.max()} (at position {ones[np.argmax(gaps)]:,}), "
         f"mean = {gaps.mean():.2f}, median = {np.median(gaps):.0f}")
    return gaps.max()


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--bits", default="results/e2_bits_2pow31.bin")
    ap.add_argument("--mersenne-results", default="results/mersenne_bits.txt",
                    help="reference Mersenne bits (e-2); empty string skips the check")
    ap.add_argument("--pmh-results", default="results/pmh_verified_primes.txt",
                    help="reference PMH triples (e-2); empty string skips the check")
    ap.add_argument("--pmh-max-p", type=int, default=10_000_000)
    ap.add_argument("--pmh-max-k", type=int, default=8)
    ap.add_argument("--v2-max-n", type=int, default=10_000_000)
    ap.add_argument("--gap-prefix-bits", type=int, default=2 ** 26)
    ap.add_argument("--max-position", type=int, default=None,
                    help="cap on bit positions used (certified range); default: all bits")
    ap.add_argument("--out", default="results/bitstring_analysis.txt")
    args = ap.parse_args()

    t0 = time.time()
    b = load_bits(args.bits)[:-64]  # remove fixed-point guard bits

    lines = []
    def emit(s):
        print(s)
        lines.append(s)

    emit(f"loaded {len(b):,} bits from {args.bits}")
    ok = cross_check_mersenne(b, args.mersenne_results, emit)

    # overall density cross-check (gmpy2 run reported 0.499992)
    n_top = 2 ** 30
    dens = np.count_nonzero(b[:n_top]) / n_top
    emit(f"[5] overall 1-bit density, first 2^30 positions: {dens:.6f}")

    primes = primes_up_to(args.pmh_max_p)
    emit(f"[2] sieved {len(primes):,} primes up to {args.pmh_max_p:,}")
    witness, found = pmh_witness_search(b, primes, args.pmh_max_k, args.max_position)
    cap = args.max_position if args.max_position is not None else len(b)
    emit(f"    PMH witnesses found for {found.sum():,}/{len(primes):,} primes "
         f"(k <= {args.pmh_max_k}, positions <= {cap:,})")
    kvals, counts = np.unique(witness[found], return_counts=True)
    emit("    witness-k distribution: " +
         ", ".join(f"k={int(k)}: {c:,}" for k, c in zip(kvals, counts)))
    cross_check_pmh(b, witness, found, primes, args.pmh_results, emit)

    v2_factorial_stats(b, args.v2_max_n, emit)
    if args.gap_prefix_bits > 0:
        gap_stats(b, args.gap_prefix_bits, emit)

    emit(f"[1] Mersenne cross-check passed: {ok}")
    emit(f"total runtime: {time.time() - t0:.1f}s")
    with open(args.out, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"wrote summary to {args.out}")


if __name__ == "__main__":
    main()
