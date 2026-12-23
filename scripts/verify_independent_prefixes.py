#!/usr/bin/env python3
"""Independent bit-prefix verifier for the saved binary expansions of e-2 and pi-3.

Verifies that the first N bits (default N = 2^20) of the current claimed bit
files `results/e2_bits_2pow31.bin` and `results/pi_bits_2pow30.bin` match an
INDEPENDENTLY computed enclosure of the true values, using gmpy2/MPFR directed
rounding. The legacy `e2_bits_2pow30.bin` is checked only when its path is
explicitly supplied.

TRUST BASE (read this before citing the result)
-----------------------------------------------
* The independent trust base of this check is **MPFR correct rounding**:
  MPFR guarantees that `exp`, `atan` and the basic arithmetic operations
  return the correctly rounded value in the requested rounding direction
  (here: toward -inf for lower endpoints, toward +inf for upper endpoints).
  Everything else in this script (exact mpq/mpz conversions, integer
  floors, shifts, byte reading) is exact integer/rational arithmetic.
* The claimed files were produced by a *different* method: exact rational
  binary splitting (scripts/compute_mersenne_bits.py for e-2 via the
  factorial series, scripts/compute_pi_bits.py for pi-3 via the Hwang
  Chien-Lih machin-like formula).  This verifier instead uses MPFR `exp`
  for e-2 and the **classic Machin** formula pi/4 = 4*atan(1/5) -
  atan(1/239) for pi-3 (deliberately NOT the Hwang formula), with MPFR
  floating-point directed rounding instead of exact rationals.  Agreement
  between the two code paths is therefore meaningful independent evidence.
* SCOPE LIMITATION: this is a **prefix check, not a full-file
  verification**.  A PASS covers only the first N bits of a file; bits at
  positions > N in the file are NOT verified by this run (use a larger
  --max-bit to extend the checked prefix, up to the file's own length).

METHOD
------
1. Directed enclosure.  At MPFR precision P = N + guard + slack, compute
   mpfr endpoints x_lo <= x <= x_hi with every operation rounded outward
   (RoundDown chain for x_lo, RoundUp chain for x_hi).  For pi-3 the
   negative Machin term -atan(1/239) is rounded OUTWARD: the lower
   endpoint subtracts the UPPER endpoint of atan(1/239) and vice versa
   (see `outward_sub`; using the same-side endpoint there would invalidate
   the bound).
2. Integer conversion only after enclosure.  The mpfr endpoints are
   converted to exact rationals (mpq(mpfr) is exact) and only then floored
   after scaling by 2^Q, Q = N + guard:
       A = floor(2^Q * x_lo),  B = floor(2^Q * x_hi)   (exact mpz)
   so A <= floor(2^Q * x) <= B.
3. Nested-floor comparison.  The claimed file stores
   W = floor(2^Q_file * x) as a big-endian Q_file-bit window (Q_file =
   8 * filesize); its first N bits are the integer P = floor(2^N * x)
   (leading zeros included).  By the nested-floor identity
   floor(floor(y) / 2^g) = floor(y / 2^g),
       floor(2^N * x) = floor(floor(2^Q * x) / 2^guard) in [A>>guard, B>>guard].
   The check is:  A>>guard <= P <= B>>guard, and when A>>guard == B>>guard
   the prefix is pinned exactly and P must equal it.

Usage:
    scripts/.venv/bin/python scripts/verify_independent_prefixes.py \
        [--max-bit 20] [--guard 64] [--slack 32] [--out results/...txt] \
        [--with-tests] [--e2-2pow30 PATH] [--e2-2pow31 PATH] [--pi-2pow30 PATH]
"""

import argparse
import datetime
import hashlib
import os
import platform
import shlex
import subprocess
import sys
import time

try:
    import gmpy2
    from gmpy2 import mpfr, mpq, mpz
except ImportError:
    sys.exit("gmpy2 is required: pip install gmpy2 (or use scripts/.venv/bin/python)")

MIN_GUARD = 64          # task requirement: at least 64 guard bits
DEFAULT_GUARD = 64
DEFAULT_SLACK = 32      # extra MPFR precision bits beyond N + guard
DEFAULT_MAX_BIT = 20    # default N = 2^20
MAX_MAX_BIT = 31        # files are at most 2^31 + 64 bits

# Classic Machin (1706): pi/4 = 4*atan(1/5) - atan(1/239).
# Deliberately NOT the Hwang Chien-Lih formula used by compute_pi_bits.py.
MACHIN_TERMS = ((4, 5), (-1, 239))

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


# ---------------------------------------------------------------------------
# Directed-rounding enclosure helpers (the logic unit-tested in
# scripts/test_verify_independent_prefixes.py)
# ---------------------------------------------------------------------------

def directed_contexts(prec):
    """Return (ctx_rd, ctx_ru): MPFR contexts at `prec` bits rounding toward
    -inf / +inf.  All enclosure arithmetic goes through these so every
    operation is correctly rounded in the safe direction."""
    ctx_rd = gmpy2.context(precision=prec, round=gmpy2.RoundDown)
    ctx_ru = gmpy2.context(precision=prec, round=gmpy2.RoundUp)
    return ctx_rd, ctx_ru


def outward_sub(ctx_rd, ctx_ru, pos_lo, pos_hi, neg_lo, neg_hi):
    """Enclose pos - neg given pos in [pos_lo, pos_hi], neg in [neg_lo, neg_hi].

    The NEGATIVE term must be rounded outward: the lower endpoint subtracts
    neg_hi (the largest possible neg), the upper endpoint subtracts neg_lo.
    Using neg_lo for the lower endpoint would give pos_lo - neg_lo, which is
    NOT a valid lower bound of pos - neg in general.
    """
    lo = ctx_rd.sub(pos_lo, neg_hi)
    hi = ctx_ru.sub(pos_hi, neg_lo)
    return lo, hi


def enclose_e_minus_2(prec):
    """Directed MPFR enclosure of e - 2 via exp(1): x_lo <= e-2 <= x_hi."""
    ctx_rd, ctx_ru = directed_contexts(prec)
    one, two = mpfr(1), mpfr(2)
    e_lo = ctx_rd.exp(one)          # <= e   (MPFR correct rounding, toward -inf)
    e_hi = ctx_ru.exp(one)          # >= e   (toward +inf)
    x_lo = ctx_rd.sub(e_lo, two)    # <= e - 2
    x_hi = ctx_ru.sub(e_hi, two)    # >= e - 2
    return x_lo, x_hi


def _atan_reciprocal_enclosure(ctx_rd, ctx_ru, q):
    """Enclose atan(1/q) for integer q >= 2 (1/q is not dyadic, so the
    reciprocal itself needs directed rounding; atan is increasing)."""
    inv_lo = ctx_rd.div(mpfr(1), mpfr(q))   # <= 1/q
    inv_hi = ctx_ru.div(mpfr(1), mpfr(q))   # >= 1/q
    a_lo = ctx_rd.atan(inv_lo)               # <= atan(1/q)
    a_hi = ctx_ru.atan(inv_hi)               # >= atan(1/q)
    return a_lo, a_hi


def enclose_pi_minus_3(prec):
    """Directed MPFR enclosure of pi - 3 via classic Machin:
    pi/4 = 4*atan(1/5) - atan(1/239), with outward rounding on the
    negative term.  Returns x_lo <= pi-3 <= x_hi."""
    ctx_rd, ctx_ru = directed_contexts(prec)
    four = mpfr(4)
    # positive term 4*atan(1/5)
    a5_lo, a5_hi = _atan_reciprocal_enclosure(ctx_rd, ctx_ru, MACHIN_TERMS[0][1])
    pos_lo = ctx_rd.mul(a5_lo, four)         # <= 4*atan(1/5)
    pos_hi = ctx_ru.mul(a5_hi, four)         # >= 4*atan(1/5)
    # negative term atan(1/239) (coefficient -1)
    a239_lo, a239_hi = _atan_reciprocal_enclosure(ctx_rd, ctx_ru, MACHIN_TERMS[1][1])
    # pi/4 enclosure with outward rounding on the negative term
    pi4_lo, pi4_hi = outward_sub(ctx_rd, ctx_ru, pos_lo, pos_hi, a239_lo, a239_hi)
    # pi = 4 * pi/4, then subtract 3
    pi_lo = ctx_rd.mul(pi4_lo, four)
    pi_hi = ctx_ru.mul(pi4_hi, four)
    x_lo = ctx_rd.sub(pi_lo, mpfr(3))
    x_hi = ctx_ru.sub(pi_hi, mpfr(3))
    return x_lo, x_hi


def floor_mpq(q):
    """Exact floor of an mpq >= 0 via integer division of numerator by
    denominator (GMP mpz_fdiv_q, cross-validated against Python ints at
    2^20-bit scale).

    WARNING (gmpy2 2.3.2 bug, found while building this verifier):
    gmpy2.floor() on an mpq is WRONG for large values -- it returns
    double-precision-rounded results (relative error ~2^-45; e.g.
    floor(mpq(N, 2^22)) was off by ~1.45e13 for a 120-bit N, and
    q - gmpy2.floor(q) fell far outside [0,1)).  Do not use gmpy2.floor
    on mpq here; use this helper.  (gmpy2.floor on mpfr/mpz was not
    observed to be affected, and is not used on mpq anywhere in this
    file.)"""
    return q.numerator // q.denominator


def endpoints_to_scaled_integers(x_lo, x_hi, Q):
    """Convert the directed mpfr endpoints to exact integers, ONLY after the
    enclosure x_lo <= x <= x_hi has been established:
        A = floor(2^Q * x_lo), B = floor(2^Q * x_hi)   (exact mpz arithmetic)
    so that A <= floor(2^Q * x) <= B.  mpq(mpfr) is an exact conversion
    (verified by round-trip test); the floor uses floor_mpq (see its docstring
    for the gmpy2.floor(mpq) bug)."""
    scale = mpz(1) << Q
    A = floor_mpq(mpq(x_lo) * scale)
    B = floor_mpq(mpq(x_hi) * scale)
    return A, B


def nested_floor_shift(value, g):
    """floor(value / 2^g) for exact integer `value`.

    Used with the nested-floor identity floor(floor(y)/2^g) = floor(y/2^g)
    (y real, g >= 0 integer): if A <= floor(2^(N+g) * x) <= B then
    floor(2^N * x) = floor(floor(2^(N+g)*x)/2^g) lies in
    [nested_floor_shift(A, g), nested_floor_shift(B, g)]."""
    return value >> g


def enclosure_width_ulps(x_lo, x_hi, prec):
    """Width of the enclosure in ulps at `prec` bits (exact rational
    arithmetic, then float for display only)."""
    width = mpq(x_hi) - mpq(x_lo)
    return float(width * mpq(1 << (prec - 1)))


# ---------------------------------------------------------------------------
# Claimed-file prefix reading
# ---------------------------------------------------------------------------

def read_claimed_prefix(path, N):
    """Read the first N bits of a claimed bit file.

    Layout assumption (validated implicitly by a PASS): the file is the
    big-endian encoding of W = floor(2^Q_file * x) padded to exactly
    Q_file = 8 * filesize bits (a Q_file-bit window of [0,1)); stream bit i
    (1-indexed) is bit i of x (value 2^-i), leading zeros included.  Only
    the first ceil(N/8) bytes are read.  Returns (P, Q_file, size, head)
    where P = floor(2^N * x) as claimed by the file."""
    size = os.path.getsize(path)
    Q_file = size * 8
    nbytes = (N + 7) // 8
    with open(path, "rb") as f:
        head = f.read(nbytes)
    if len(head) < nbytes:
        raise ValueError(f"{path}: file too small for N={N} bits")
    V = int.from_bytes(head, "big")
    P = V >> (8 * nbytes - N)     # top N bits of the stream
    return P, Q_file, size, head


# ---------------------------------------------------------------------------
# Verification driver
# ---------------------------------------------------------------------------

def safe_error(exc, path):
    """Exception text with the input path reduced to its basename."""
    path_text = os.fspath(path)
    basename = os.path.basename(path_text)
    message = str(exc)
    for value in sorted({path_text, os.path.abspath(path_text)}, key=len, reverse=True):
        message = message.replace(value, basename)
    return message


def verify_prefix(label, path, enclosure_fn, N, guard, slack):
    """Verify the first N bits of `path` against an independent enclosure.

    Returns a result dict with an honest verdict label:
      PASS       prefix pinned exactly (A>>g == B>>g) and P equals it
      PASS-WEAK  enclosure spans a prefix boundary but P lies inside
                 [A>>g, B>>g] (consistent, but not a pinpoint check;
                 increase --guard/--slack to pin it)
      FAIL       P outside [A>>g, B>>g]
      ERROR      file/parameter problem (details in 'error')
    """
    t0 = time.time()
    res = {"label": label, "path": path, "N": N, "guard": guard,
           "slack": slack, "verdict": "ERROR"}
    try:
        size = os.path.getsize(path)
    except OSError as e:
        res["error"] = safe_error(e, path)
        return res
    if N > size * 8:
        res["error"] = f"N={N} exceeds the file's {size * 8} bits"
        return res
    try:
        P, Q_file, size, head = read_claimed_prefix(path, N)
    except (OSError, ValueError) as e:
        res["error"] = safe_error(e, path)
        return res
    res.update(P=P, Q_file=Q_file, size=size, head=head)

    Q = N + guard
    prec = Q + slack
    res["Q"] = Q
    res["prec"] = prec
    x_lo, x_hi = enclosure_fn(prec)
    if not x_lo <= x_hi:
        res["error"] = "internal error: directed endpoints not ordered"
        return res
    res["width_ulps"] = enclosure_width_ulps(x_lo, x_hi, prec)

    # exact integer conversion only after the enclosure is established
    A, B = endpoints_to_scaled_integers(x_lo, x_hi, Q)
    if not (0 <= A <= B < (mpz(1) << Q)):
        res["error"] = "internal error: scaled endpoints outside [0, 2^Q)"
        return res
    res["A"] = A
    res["B"] = B
    res["int_width"] = int(B - A)

    # nested-floor comparison of shifted endpoints against the claimed prefix
    lo_pref = nested_floor_shift(A, guard)
    hi_pref = nested_floor_shift(B, guard)
    res["lo_pref"] = lo_pref
    res["hi_pref"] = hi_pref
    res["pinned"] = lo_pref == hi_pref
    if res["pinned"]:
        res["verdict"] = "PASS" if P == lo_pref else "FAIL"
    else:
        res["verdict"] = "PASS-WEAK" if lo_pref <= P <= hi_pref else "FAIL"
    res["runtime"] = time.time() - t0
    return res


def find_file(name, override):
    """Resolve an explicit override or a file inside this repository."""
    if override:
        return override if override != "skip" else None
    candidate = os.path.join(REPO_ROOT, "results", name)
    return candidate


def sanitized_command(args):
    """Record every option without embedding local absolute paths."""
    parts = ["scripts/verify_independent_prefixes.py",
             "--max-bit", str(args.max_bit), "--guard", str(args.guard),
             "--slack", str(args.slack)]
    if args.with_tests:
        parts.append("--with-tests")
    for option in ("e2_2pow30", "e2_2pow31", "pi_2pow30"):
        value = getattr(args, option)
        if value is not None:
            parts.extend(["--" + option.replace("_", "-"),
                          "skip" if value == "skip" else os.path.basename(value)])
    parts.extend(["--out", os.path.basename(args.out)])
    return shlex.join(parts)


def set_expected_layout(result, expected_k):
    """Attach the expected file layout and fail closed on a mismatch."""
    result["expected_k"] = expected_k
    result["expected_q"] = (1 << expected_k) + 64
    if result["verdict"] != "ERROR" and result["Q_file"] != result["expected_q"]:
        result["verdict"] = "FAIL"
    return result


def cross_check_e2(a, b):
    """Return (report line, agreement) for the shared legacy/current prefix."""
    n = min(a["N"], b["N"])
    same = (a["P"] >> (a["N"] - n)) == (b["P"] >> (b["N"] - n))
    line = (f"e2_bits_2pow30.bin vs e2_bits_2pow31.bin, first {n:,} bits: "
            f"{'IDENTICAL' if same else 'DIFFER'}")
    return line, same


def failure_reasons(results, cross_ok, test_summary):
    """All conditions that must prevent a successful verifier exit."""
    reasons = [f"{r['label']}: {r['verdict']}"
               for r in results if r["verdict"] != "PASS"]
    if not results:
        reasons.append("no files were checked")
    if not cross_ok:
        reasons.append("cross-file prefix mismatch")
    if test_summary is not None and test_summary["returncode"] != 0:
        reasons.append("helper unit tests failed")
    return reasons


def fmt_int_head(v, bits=64):
    """First `bits` bits of nonnegative integer v as hex (for display)."""
    if v == 0:
        return "0x" + "0" * (bits // 4)
    h = hex(int(v))[2:]
    return "0x" + h[: bits // 4]


def build_report(results, params, cross_checks, elapsed_total, test_summary=None,
                 failures=()):
    L = []
    A = L.append
    A("===================================================================")
    A(" Independent bit-prefix verification (MPFR directed rounding)")
    A("===================================================================")
    A(f"date: {datetime.datetime.now().astimezone().isoformat(timespec='seconds')}")
    A(f"platform: {platform.machine()}, {platform.system()} {platform.release()}")
    A(f"python: {platform.python_version()}  gmpy2: {gmpy2.version()}  "
      f"MPFR: {gmpy2.mpfr_version()}  GMP: {gmpy2.mp_version()}")
    A(f"command: {params['command']}")
    A("overall verdict: " + ("PASS" if not failures else "FAIL"))
    for reason in failures:
        A(f"  - {reason}")
    A("")
    A("TRUST BASE: MPFR correct rounding (directed) is the independent")
    A("trust base of this check: every exp/atan/arithmetic operation is")
    A("correctly rounded toward -inf (lower endpoints) or +inf (upper).")
    A("All post-enclosure steps (mpq conversion, scaling, floors, shifts,")
    A("byte comparisons) are exact integer/rational arithmetic.")
    A("The claimed files were computed by a different method (exact")
    A("rational binary splitting; Hwang formula for pi-3), this run uses")
    A("MPFR exp for e-2 and classic Machin for pi-3.")
    A("SCOPE: this is a PREFIX CHECK, not a full-file verification; only")
    A("the first N bits of each file are covered (see limitations below).")
    A("")
    A(f"parameters: N = 2^{params['max_bit']} = {params['N']:,} bits, "
      f"guard = {params['guard']} (min {MIN_GUARD}), slack = {params['slack']}, "
      f"MPFR precision = N + guard + slack = {params['N'] + params['guard'] + params['slack']:,} bits")
    A("")
    for r in results:
        A(f"--- {r['label']} ---")
        A(f"path: {os.path.basename(r['path'])}")
        if r["verdict"] == "ERROR":
            A(f"verdict: ERROR ({r.get('error')})")
            A("")
            continue
        A(f"file size: {r['size']:,} bytes -> Q_file = {r['Q_file']:,} bits"
          + (f"  (expected 2^{r['expected_k']} + 64 = {r['expected_q']:,}: "
             f"{'match' if r['Q_file'] == r['expected_q'] else 'MISMATCH'})"
             if r.get("expected_q") else ""))
        A(f"claimed prefix P = first {r['N']:,} bits of file: "
          f"head {fmt_int_head(r['P'])}... popcount {bin(int(r['P'])).count('1'):,}")
        A(f"sha256 of first {(r['N'] + 7) // 8:,} bytes: {hashlib.sha256(r['head']).hexdigest()}")
        A(f"MPFR precision used: {r['prec']:,} bits; enclosure width "
          f"{r['width_ulps']:.2f} ulps; scaled-integer width B - A = {r['int_width']}")
        A(f"nested-floor shifted endpoints: [A>>{r['guard']}, B>>{r['guard']}] "
          f"= [{fmt_int_head(r['lo_pref'])}..., {fmt_int_head(r['hi_pref'])}...]"
          f"  (pinned: {r['pinned']})")
        A(f"verdict: {r['verdict']}")
        A(f"runtime: {r['runtime']:.2f}s")
        A("")
    if cross_checks:
        A("--- cross-checks between claimed files ---")
        for c in cross_checks:
            A(c)
        A("")
    if test_summary is not None:
        A("--- helper-logic unit tests (scripts/test_verify_independent_prefixes.py) ---")
        A(f"ran via --with-tests: returncode {test_summary['returncode']}, "
          f"runtime {test_summary['runtime']:.2f}s")
        for line in test_summary["tail"]:
            A(f"  {line}")
        A("")
    A("--- limitations (honest evidence labels) ---")
    A(f"* Prefix check only: bits at positions > {params['N']:,} in each file")
    A("  are NOT verified by this run.  A PASS says nothing about the")
    A("  remainder of any file.  Re-run with larger --max-bit to extend.")
    A("* PASS-WEAK (if any) means the enclosure spanned a prefix boundary;")
    A("  the claimed prefix is consistent but not pinned.  Increase")
    A("  --guard/--slack and re-run to pin it.")
    A("* Layout assumption: each file is the big-endian Q_file-bit window")
    A("  (Q_file = 8 * filesize) of floor(2^Q_file * x); stream bit i is")
    A("  bit i of x.  A shifted layout would fail the check.")
    A("* MPFR correct rounding itself is trusted (documented MPFR")
    A("  guarantee); it is the independent trust base, not a proof.")
    A("* gmpy2 2.3.2 has a large-mpq floor counterexample; this verifier")
    A("  avoids that call and floors via exact mpz numerator//denominator")
    A("  division (floor_mpq), cross-validated against Python ints. The")
    A("  helper tests also pass on versions where the external bug is fixed.")
    A(f"* total runtime: {elapsed_total:.2f}s")
    A("===================================================================")
    return "\n".join(L) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--max-bit", type=int, default=DEFAULT_MAX_BIT,
                    help=f"verify the first N = 2^max-bit bits (default {DEFAULT_MAX_BIT}; "
                         f"range 1..{MAX_MAX_BIT})")
    ap.add_argument("--guard", type=int, default=DEFAULT_GUARD,
                    help=f"guard bits below the checked prefix (default {DEFAULT_GUARD}, "
                         f"minimum {MIN_GUARD})")
    ap.add_argument("--slack", type=int, default=DEFAULT_SLACK,
                    help=f"extra MPFR precision bits beyond N+guard (default {DEFAULT_SLACK})")
    ap.add_argument("--e2-2pow30", default=None,
                    help="optional legacy e-2 file to include (default: skipped)")
    ap.add_argument("--e2-2pow31", default=None, help="path override (or 'skip')")
    ap.add_argument("--pi-2pow30", default=None, help="path override (or 'skip')")
    ap.add_argument("--out", default=os.path.join(REPO_ROOT, "results",
                                                  "independent_prefix_verification.txt"))
    ap.add_argument("--with-tests", action="store_true",
                    help="run scripts/test_verify_independent_prefixes.py first and "
                         "include its summary in the report")
    args = ap.parse_args(argv)

    if not 1 <= args.max_bit <= MAX_MAX_BIT:
        ap.error(f"--max-bit must be in 1..{MAX_MAX_BIT}")
    if args.guard < MIN_GUARD:
        ap.error(f"--guard must be >= {MIN_GUARD} (task requirement)")
    if args.slack < 8:
        ap.error("--slack must be >= 8")
    N = 1 << args.max_bit
    params = {"max_bit": args.max_bit, "N": N, "guard": args.guard,
              "slack": args.slack, "command": sanitized_command(args)}

    targets = [
        ("e2_bits_2pow31.bin (e-2, MPFR exp)", "e2_bits_2pow31.bin",
         args.e2_2pow31, enclose_e_minus_2, 31),
        ("pi_bits_2pow30.bin (pi-3, classic Machin)", "pi_bits_2pow30.bin",
         args.pi_2pow30, enclose_pi_minus_3, 30),
    ]
    if args.e2_2pow30 is not None:
        targets.insert(0,
            ("e2_bits_2pow30.bin (legacy e-2, MPFR exp)", "e2_bits_2pow30.bin",
             args.e2_2pow30, enclose_e_minus_2, 30))

    test_summary = None
    if args.with_tests:
        t_test = time.time()
        test_script = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                   "test_verify_independent_prefixes.py")
        proc = subprocess.run([sys.executable, test_script],
                              capture_output=True, text=True)
        tail = [l for l in (proc.stderr or proc.stdout).strip().splitlines()
                if l.strip()][-3:]
        test_summary = {"returncode": proc.returncode,
                        "tail": tail[-3:],
                        "runtime": time.time() - t_test}
        print(f"unit tests: returncode {proc.returncode} "
              f"({'; '.join(test_summary['tail'])})", flush=True)

    t0 = time.time()
    results = []
    for label, name, override, fn, expected_k in targets:
        path = find_file(name, override)
        if path is None:
            continue
        r = verify_prefix(label, path, fn, N, args.guard, args.slack)
        results.append(set_expected_layout(r, expected_k))
        print(f"{label}: {r['verdict']}"
              + (f" ({r.get('error')})" if r['verdict'] == 'ERROR' else
                 f"  pinned={r.get('pinned')}  runtime={r.get('runtime', 0):.2f}s"),
              flush=True)

    # cross-check: the two e-2 files must agree on their shared prefix
    cross = []
    cross_ok = True
    by_name = {os.path.basename(r["path"]): r for r in results if r["verdict"] != "ERROR"}
    a, b = by_name.get("e2_bits_2pow30.bin"), by_name.get("e2_bits_2pow31.bin")
    if a and b:
        line, cross_ok = cross_check_e2(a, b)
        cross.append(line)
    elapsed = time.time() - t0
    failures = failure_reasons(results, cross_ok, test_summary)

    report = build_report(results, params, cross, elapsed, test_summary, failures)
    print(report)
    out = args.out
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    with open(out, "w") as f:
        f.write(report)
    print(f"wrote report to {out}")

    if failures:
        print("verification failed: " + "; ".join(failures), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
