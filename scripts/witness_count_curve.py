#!/usr/bin/env python3
"""Witness-count curve W(n) for e-2 and pi-3, and an analytic-extendability probe.

W(x, n) = #{ p prime : exists m <= n with bit_m(x) = 1 and p | m }
        = number of distinct primes in the prime spectrum of x witnessed by the
          first n bits.

Experiments:
  1. W(n) vs pi(n) (prime counting) at various n — does W track pi(n)?
  2. Finite differences Delta^k W(0) for k up to K — the Newton series
     sum_k Delta^k W(0) * binom(z,k) is the canonical entire interpolant of the
     sequence W(0), W(1), ...  Its convergence/growth tells us whether W admits
     a holomorphic extension of small exponential type (Carlson territory).
     We report |Delta^k W(0)|^(1/k), which should stay < pi for a type-<pi
     extension to be plausible.

Usage: scripts/.venv/bin/python scripts/witness_count_curve.py
"""
import numpy as np
from math import comb, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"


def load_bits(path):
    return np.unpackbits(np.fromfile(path, dtype=np.uint8))


def primes_upto(n):
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = False
    return np.nonzero(sieve)[0]


def first_witnesses(bits, max_prime):
    """For each prime p <= max_prime, smallest m = k*p <= len(bits) with bit_m = 1."""
    n = len(bits)
    fw = {}
    for p in primes_upto(min(max_prime, n)):
        p = int(p)
        seg = bits[p - 1 :: p]
        idx = np.nonzero(seg)[0]
        if len(idx):
            fw[p] = int(idx[0] + 1) * p
    return fw


def W_from_fw(fw, n):
    """W(n) = #{primes whose first witness <= n}."""
    return sum(1 for m in fw.values() if m <= n)


def W_small(bits, n):
    """Exact W(j) for j <= n by direct factorization (small n only)."""
    def prime_factors(m):
        fs = set()
        d = 2
        while d * d <= m:
            while m % d == 0:
                fs.add(d)
                m //= d
            d += 1
        if m > 1:
            fs.add(m)
        return fs
    seen = set()
    out = []
    for j in range(0, n + 1):
        if j >= 1 and bits[j - 1] == 1:
            seen |= prime_factors(j)
        out.append(len(seen))
    return out


def finite_diffs(seq, K):
    """Delta^k seq(0) for k = 0..K, exact integers."""
    # iterative difference table
    d = list(seq[: K + 1])
    diffs = [d[0]]
    for k in range(1, K + 1):
        d = [d[i + 1] - d[i] for i in range(len(d) - 1)]
        diffs.append(d[0])
    return diffs


def main():
    lines = []
    # Compute witnesses through the largest prefix evaluated below.  A smaller
    # prime cap would silently omit primes in (maxp, n] and distort W(n)/pi(n).
    max_n = 10_000_000
    for name, fname in [("e-2", "e2_bits_2pow31.bin"),
                        ("pi-3", "pi_bits_2pow30.bin")]:
        maxp = max_n
        bits = load_bits(RESULTS / fname)[:-64]
        lines.append(f"=== {name} ===")
        fw = first_witnesses(bits, maxp)
        lines.append(f"primes with first witness computed: {len(fw)} (p <= {maxp})")
        # W(n) vs pi(n)
        lines.append("n, W(n), pi(n), W/pi:")
        for n in [100, 1000, 10_000, 100_000, 1_000_000, max_n]:
            if n > len(bits):
                break
            w = W_from_fw(fw, n)
            pin = int(len(primes_upto(n)))
            lines.append(f"  n={n:>9}: W={w:>8}  pi(n)={pin:>8}  ratio={w/pin:.4f}")
        # finite differences of W at 0 (small-n exact values)
        K = 200
        seq = W_small(bits, K)
        lines.append(f"W(0..{K}) (first 30): {seq[:30]}")
        diffs = finite_diffs(seq, K)
        lines.append("k, Delta^k W(0), |Delta^k|^(1/k):")
        for k in list(range(0, 21)) + [30, 40, 50, 75, 100, 150, 200]:
            v = abs(diffs[k])
            root = v ** (1.0 / k) if k > 0 and v > 0 else 0.0
            lines.append(f"  k={k:>3}: |Delta^k|={v:>12}  root={root:.4f}")
        # max root over k in [50, 200] as a type proxy
        roots = [abs(diffs[k]) ** (1.0 / k) for k in range(50, K + 1) if diffs[k] != 0]
        lines.append(f"max |Delta^k|^(1/k) for k in [50,{K}]: {max(roots):.4f}  (pi = 3.1416)")
        lines.append("")
    out = RESULTS / "witness_count_curve.txt"
    out.write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
    print(f"written to {out}")


if __name__ == "__main__":
    main()
