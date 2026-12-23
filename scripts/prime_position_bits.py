#!/usr/bin/env python3
"""Track 2 (arithmetic route): prime-position bit statistics for e-2 and pi-3.

The "k=1 conjecture": if bit_p(x) = 1 for infinitely many primes p, then
P(x) is infinite (each such p divides the 1-bit position p itself).
Under a random-bit model, bit_p = 1 with probability 1/2 independently,
so the fraction of primes p <= N with bit_p = 1 should approach 1/2.

We measure this fraction over ALL primes up to the bitstring length,
and by prime deciles, for e-2 (2^31 bits) and pi-3 (2^30 bits).

Also verifies the approximant mod-p structure lemma (proposed for Lean):
for prime p <= N, A_N = sum_{k<=N} N!/k!  satisfies
    A_N === sum_{j=0}^{p-1} (N)_j   (mod p)   [falling factorials]
because N!/k! === 0 (mod p) whenever N-k >= p (product of >= p consecutive
integers contains a multiple of p).  Hence A_N mod p depends only on N mod p.
"""
import numpy as np


def primes_upto(n):
    """Odd-only sieve: returns all primes <= n."""
    if n < 2:
        return np.array([], dtype=np.int64)
    size = n // 2  # odd numbers 3,5,...,2*size-1 represented by index k -> 2k+1... use k -> 2k+3
    sieve = np.ones(size, dtype=bool)  # index k represents odd number 2k+3
    limit = int(n ** 0.5)
    for p in range(3, limit + 1, 2):
        if sieve[(p - 3) // 2]:
            start = (p * p - 3) // 2
            sieve[start::p] = False
    odds = 2 * np.flatnonzero(sieve) + 3
    return np.concatenate(([2], odds)).astype(np.int64)


def bit_stats(bitsfile, N, label):
    print(f"=== {label}: {bitsfile} (N = 2^{N.bit_length()-1} = {N:,}) ===")
    raw = np.fromfile(bitsfile, dtype=np.uint8)
    if raw.size * 8 < N:
        raise ValueError(f"{bitsfile} has fewer than {N} bits")
    primes = primes_upto(N)
    # Read only prime positions, in numpy's big-endian bit order.  This avoids
    # unpacking billions of bits merely to select a small subset of them.
    positions = primes - 1  # position 1 is the first bit
    bitvals = (raw[positions // 8] >> (7 - positions % 8)) & 1
    total = len(primes)
    ones = int(bitvals.sum())
    print(f"  primes <= N: {total:,}; with bit_p = 1: {ones:,} ({ones/total:.4%})")
    # decile breakdown
    print("  fraction bit_p=1 by prime decile:")
    edges = np.linspace(0, total, 11).astype(int)
    for d in range(10):
        lo, hi = edges[d], edges[d + 1]
        if hi > lo:
            frac = bitvals[lo:hi].mean()
            print(f"    decile {d+1}: primes #{lo+1:,}..#{hi:,} "
                  f"(p ~ {primes[lo]:,}..{primes[hi-1]:,}): {frac:.4%}")
    return ones / total


def verify_modp_structure():
    print()
    print("=== Approximant mod-p structure (proposed Lean lemma) ===")
    from math import factorial
    def A(N):
        # A_N = sum_{k=0}^{N} N!/k!  (exact integer)
        f = factorial(N)
        return sum(f // factorial(k) for k in range(N + 1))
    def falling(N, j):
        r = 1
        for t in range(j):
            r *= (N - t)
        return r
    ok = True
    for p in [2, 3, 5, 7, 11, 13]:
        for N in range(p, p + 12):
            lhs = A(N) % p
            rhs = sum(falling(N, j) for j in range(p)) % p
            if lhs != rhs:
                ok = False
                print(f"  MISMATCH p={p} N={N}: {lhs} vs {rhs}")
        # periodicity: A_N mod p depends only on N mod p
        vals = {}
        periodic = True
        for N in range(p, 4 * p):
            r = N % p
            v = A(N) % p
            if r in vals and vals[r] != v:
                periodic = False
            vals[r] = v
        print(f"  p={p}: A_N mod p == sum of falling factorials: checked; "
              f"periodic in N mod p: {periodic}")
        ok = ok and periodic
    print(f"  all checks passed: {ok}")


if __name__ == "__main__":
    bit_stats("results/e2_bits_2pow31.bin", 1 << 31, "e-2")
    print()
    bit_stats("results/pi_bits_2pow30.bin", 1 << 30, "pi-3")
    verify_modp_structure()