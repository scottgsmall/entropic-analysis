#!/usr/bin/env python3
"""Verify PMH text records, Lean data blocks, and exact witness conditions.

Usage: python3 scripts/verify_pmh_data.py

The script uses only the Python standard library. It checks:
  1. results/pmh_verified_primes.txt has 550 unique (p, k, N) records;
  2. PrimeMultiples*.lean data blocks contain exactly the same records;
  3. every record satisfies the exact pmhWitnessValid arithmetic condition.
"""
from pathlib import Path
from math import factorial
import re

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results" / "pmh_verified_primes.txt"
MODULES = ROOT / "HolarchicAnalysis"


def read_text_records():
    records = []
    for line in RESULTS.read_text().splitlines():
        if line.strip():
            records.append(tuple(map(int, line.split())))
    return records


def read_lean_records():
    records = []
    pattern = re.compile(
        r"def\s+pmhData(?!All\b)\w*\s*:\s*List[^\n]*:=\s*\[(.*?)\]", re.S
    )
    triple = re.compile(r"\((\d+),\s*(\d+),\s*(\d+)\)")
    for path in sorted(MODULES.glob("PrimeMultiples*.lean")):
        text = path.read_text()
        blocks = pattern.findall(text)
        entries = [
            tuple(map(int, match))
            for block in blocks
            for match in triple.findall(block)
        ]
        print(f"{path.name}: {len(entries)} data records")
        records.extend(entries)
    return records


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0:2] = [False, False]
    for p in range(2, int(n ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p : n + 1 : p] = [False] * (((n - p * p) // p) + 1)
    return {p for p, is_prime in enumerate(sieve) if is_prime}


def v2_factorial(n):
    total = 0
    while n:
        n //= 2
        total += n
    return total


def verify_witnesses(records):
    """Check every record against the exact `pmhWitnessValid` definition."""
    primes = primes_upto(max(p for p, _, _ in records))
    by_n = {}
    for p, k, n in records:
        by_n.setdefault(n, []).append((p, k))

    a = 0
    factorial_n = 1
    checked = 0
    for n in range(2, max(by_n) + 1):
        a = 1 if n == 2 else n * a + 1
        factorial_n *= n
        # v2_factorial(n) is the valuation of the current n!, not an increment.
        v2 = v2_factorial(n)
        assert v2 == n - bin(n).count("1"), (n, "Legendre valuation mismatch")
        if n <= 32:  # independently anchor the iterative recurrence and factorial
            direct_factorial = factorial(n)
            direct_a = sum(direct_factorial // factorial(j) for j in range(2, n + 1))
            assert factorial_n == direct_factorial, (n, "factorial mismatch")
            assert a == direct_a, (n, "partial-sum mismatch")
        for p, k in by_n.get(n, []):
            assert p in primes, (p, k, n, "not prime")
            assert 1 <= k and 2 <= n, (p, k, n, "bad bounds")
            assert k * p <= v2, (p, k, n, "outside agreement region")
            bit = ((a * (1 << (k * p))) // factorial_n) % 2
            assert bit == 1, (p, k, n, "witness bit is not one")
            checked += 1
    return checked


def main():
    expected = read_text_records()
    actual = read_lean_records()
    assert len(expected) == 550, len(expected)
    assert len(set(expected)) == len(expected), "duplicate text records"
    assert len(set(actual)) == len(expected), (len(set(actual)), len(expected))
    assert set(actual) == set(expected), "Lean and text records differ"
    checked = verify_witnesses(expected)
    repeated = len(actual) - len(set(actual))
    print(f"Text records: {len(expected)}; Lean entries: {len(actual)} "
          f"({len(set(actual))} unique; {repeated} repeated verification entries)")
    print(f"Exact witness conditions checked: {checked}")
    print("PASS: PMH data and all witness conditions verified")


if __name__ == "__main__":
    main()
