#!/usr/bin/env python3
"""Rigorous computation of the first 2^30 + 64 bits of pi - 3.

Formula (Hwang Chien-Lih 1997, verified numerically against classic Machin
inside this script before use):

    pi/4 = 183 arctan(1/239) + 32 arctan(1/1023) - 68 arctan(1/5832)
           + 12 arctan(1/110443) - 12 arctan(1/4841182) - 100 arctan(1/6826318)

Each arctan(1/q) = sum_{k>=0} (-1)^k / ((2k+1) q^{2k+1}) is an alternating
series with strictly decreasing terms, so the true sum lies between any two
consecutive partial sums — giving exact rational lower/upper bounds.

Binary splitting for arctan(1/q) over k in [a, b]:
    Q(a,b) = prod_{k=a}^b (2k+1)
    U(a,b) = sum_{k=a}^b (-1)^k q^{2(b-k)} / (2k+1)      (so S(a,b) = U/q^{2b+1})
    P(a,b) = Q(a,b) * U(a,b)  (integer)
    base [k,k]:   Q = 2k+1,  P = (-1)^k
    combine [a,m]+[m+1,b]:  Q = Ql*Qr,  P = q^{2(b-m)}*Qr*Pl + Ql*Pr

Rigor: with Q_bits = 2^30 + 64 and per-term cutoffs K_i chosen so each
term's contribution uncertainty is < 2^56, the fixed-point value
W = floor(2^Q_bits (pi - 3)) is pinned to an interval of width < 2^59.
If W_lo and W_hi agree on all bits >= 64 (checked explicitly, carries
included), every bit at position m <= 2^30 is exact.

Usage:
    scripts/.venv/bin/python scripts/compute_pi_bits.py --max-bit 30 \
        --out results/pi_bits_2pow30.bin
"""

import argparse
import math
import sys
import time

try:
    from gmpy2 import mpz
except ImportError:
    sys.exit("gmpy2 is required: pip install gmpy2 (or use scripts/.venv/bin/python)")

GUARD = 64
LEAF = 256

# (coefficient, q) terms of the Hwang Chien-Lih formula for pi/4.
FORMULA = [(183, 239), (32, 1023), (-68, 5832),
           (12, 110443), (-12, 4841182), (-100, 6826318)]


def arctan_split(a, b, q):
    """Binary splitting over k in [a,b]. Returns (P, Q) with
    Q = prod_{k=a}^b (2k+1), P = Q * sum_{k=a}^b (-1)^k q^{2(b-k)}/(2k+1).
    q must be an mpz (GMP pow is essential: Python int pow is Karatsuba-only)."""
    if b - a < LEAF:
        P = mpz(0)
        prod = mpz(1)
        q2 = q * q
        qpow = mpz(1)          # q^{2(b-k)}, k = b first
        for k in range(b, a - 1, -1):
            P = P * (2 * k + 1) + ((-1) ** k) * qpow * prod
            prod *= (2 * k + 1)
            qpow *= q2
        return P, prod
    m = (a + b) // 2
    Pl, Ql = arctan_split(a, m, q)
    Pr, Qr = arctan_split(m + 1, b, q)
    return (q ** (2 * (b - m))) * Qr * Pl + Ql * Pr, Ql * Qr


def term_bounds(q, K, Q_bits):
    """Exact rational bounds [lo, hi] on arctan(1/q) from partial sums S_K, S_{K+1}.

    q must be an mpz.  Returns (lo, hi) as (num, den) mpz pairs.
    """
    P, Q = arctan_split(0, K, q)
    qK = q ** (2 * K + 1)
    den_K = Q * qK
    # S_K = P / den_K
    # S_{K+1} = [P(2K+3)q^2 + (-1)^{K+1} Q] / [Q(2K+3) q^{2K+3}]
    num_K1 = P * (2 * K + 3) * q * q + ((-1) ** (K + 1)) * Q
    den_K1 = Q * (2 * K + 3) * qK * q * q
    # compare S_K and S_{K+1} exactly: S_K ? S_{K+1}  <=>  P*den_K1 ? num_K1*den_K
    if P * den_K1 <= num_K1 * den_K:
        lo = (P, den_K)
        hi = (num_K1, den_K1)
    else:
        lo = (num_K1, den_K1)
        hi = (P, den_K)
    return lo, hi


def choose_K(q, coef, Q_bits, guard=GUARD, slack=8):
    """Minimal K with 2^Q_bits * 4|coef| * tail(K) < 2^(guard-slack),
    where tail(K) = 1/((2K+3) q^{2K+3}) bounds the alternating-series error."""
    target = Q_bits + math.log2(4 * abs(coef)) - (guard - slack)
    lo, hi = 0, 1
    while math.log2(2 * hi + 3) + (2 * hi + 3) * math.log2(q) < target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if math.log2(2 * mid + 3) + (2 * mid + 3) * math.log2(q) >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def verify_formula():
    """Check the Hwang Chien-Lih formula against classic Machin at ~60 digits
    using exact rational arithmetic (independent code path)."""
    from fractions import Fraction

    def arctan_frac(q, digits=60):
        total = Fraction(0)
        k = 0
        limit = Fraction(1, 10 ** digits)
        while True:
            t = Fraction((-1) ** k, (2 * k + 1) * q ** (2 * k + 1))
            if abs(t) < limit:
                return total
            total += t
            k += 1

    hwang = sum(c * arctan_frac(q) for c, q in FORMULA)
    machin = 4 * arctan_frac(5) - arctan_frac(239)
    diff = abs(hwang - machin)
    ok = diff < Fraction(1, 10 ** 50)
    print(f"formula self-test vs classic Machin: diff = {float(diff):.2e} "
          f"-> {'OK' if ok else 'FAIL'}")
    if not ok:
        sys.exit("formula verification failed")


def reference_bits(nbits=256):
    """First nbits of pi-3 from an independent exact-rational Machin computation."""
    from fractions import Fraction

    def arctan_frac(q, digits):
        total = Fraction(0)
        k = 0
        limit = Fraction(1, 10 ** digits)
        while True:
            t = Fraction((-1) ** k, (2 * k + 1) * q ** (2 * k + 1))
            if abs(t) < limit:
                return total
            total += t
            k += 1

    digits = int(nbits * math.log10(2)) + 20
    pi = 4 * (4 * arctan_frac(5, digits) - arctan_frac(239, digits))
    frac = pi - 3
    W = (frac.numerator * (1 << nbits)) // frac.denominator
    return W  # floor(2^nbits (pi-3)); bit m of pi-3 is bit (nbits-m) of W


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--max-bit", type=int, default=30,
                    help="compute bits at positions 1..2^max-bit")
    ap.add_argument("--out", default="results/pi_bits_2pow30.bin")
    args = ap.parse_args()

    K_MAX_BIT = args.max_bit
    Q_bits = (1 << K_MAX_BIT) + GUARD
    print(f"target: first 2^{K_MAX_BIT} bits of pi-3 "
          f"(Q_bits = {Q_bits:,} = {Q_bits / 8 / 1e6:.1f} MB)")

    verify_formula()

    # per-term cutoffs
    cutoffs = []
    for c, q in FORMULA:
        K = choose_K(q, c, Q_bits)
        cutoffs.append(K)
        print(f"  term {c:+d} arctan(1/{q}): K = {K:,} terms "
              f"(tail < 2^-{math.log2(2 * K + 3) + (2 * K + 3) * math.log2(q):,.0f})")

    t0 = time.time()
    scale = mpz(1) << Q_bits
    three_scale = 3 * scale
    W_lo = mpz(0)
    W_hi = mpz(0)
    for (c, q), K in zip(FORMULA, cutoffs):
        t1 = time.time()
        (lo_n, lo_d), (hi_n, hi_d) = term_bounds(mpz(q), K, Q_bits)
        # contribution interval of 4c*arctan(1/q) in fixed point:
        # A <= 2^Q * 4c * S <= B for all S in [lo, hi]
        if c > 0:
            A = (scale * 4 * c * lo_n) // lo_d
            B = (scale * 4 * c * hi_n) // hi_d + 1
        else:
            A = (scale * 4 * c * hi_n) // hi_d
            B = (scale * 4 * c * lo_n) // lo_d + 1
        W_lo += A
        W_hi += B
        print(f"  term {c:+d} arctan(1/{q}): split+bounds {time.time() - t1:.1f}s "
              f"(interval width {int(B - A):,})")
    W_lo -= three_scale
    W_hi -= three_scale
    print(f"all terms done in {time.time() - t0:.1f}s; "
          f"total interval width = {int(W_hi - W_lo):,}")

    # rigor check: all bits at positions m <= 2^K_MAX_BIT correspond to bits
    # >= GUARD of W; verify W_lo and W_hi agree there (carries included).
    shift = Q_bits - (1 << K_MAX_BIT)   # = GUARD
    if (W_lo >> shift) != (W_hi >> shift):
        print("WARNING: interval too wide at guard bits; increase GUARD/cutoffs")
        sys.exit(1)
    W = W_lo
    print(f"rigor check passed: bits at positions 1..2^{K_MAX_BIT} are exact "
          f"(agreement above bit {shift})")

    # validate against independent reference
    nref = 256
    Wref = reference_bits(nref)
    got = W >> (Q_bits - nref)
    print(f"validation vs independent Machin reference ({nref} bits): "
          f"{'OK' if got == Wref else 'MISMATCH'}")
    if got != Wref:
        sys.exit(1)

    # spot checks: pi-3 = 0.14159... < 1/4, so bits 1,2 are 0; bit 3 = 1
    # (pi-3 > 1/8 = 0.125)
    b1 = (W >> (Q_bits - 1)) & 1
    b2 = (W >> (Q_bits - 2)) & 1
    b3 = (W >> (Q_bits - 3)) & 1
    print(f"spot checks: bit1={b1} (expect 0), bit2={b2} (expect 0), "
          f"bit3={b3} (expect 1)")
    assert (b1, b2, b3) == (0, 0, 1)

    nbytes = (Q_bits + 7) // 8
    with open(args.out, "wb") as f:
        f.write(int(W).to_bytes(nbytes, "big"))
    print(f"saved {Q_bits:,}-bit fixed-point value to {args.out}")

    # density of the first 2^K_MAX_BIT bits
    top = W >> GUARD
    dens = bin(int(top)).count("1") / (1 << K_MAX_BIT)
    print(f"1-bit density among first 2^{K_MAX_BIT} positions of pi-3: {dens:.6f}")


if __name__ == "__main__":
    main()
