# Included Result Files

These are small textual outputs and curated data. They are evidence within
stated finite bounds, not general theorems. Provenance and verification commands
are in `docs/reproducing-analyses.md`.

- `ai_entropy_toy_model.txt`: AI efficiency cross-check.
- `ai_heldout_benchmark.txt`: deterministic held-out harness smoke test; not
  evidence about real AI systems or physical hardware costs.
- `distributed_assignment_example.txt`: vectorized numerical cross-check of the exact
  two-task assignment example.
- `distributed_assignment_simulator.txt`: four-scenario heuristic scheduler comparison;
  not evidence of globally optimal assignment.
- `distributed_assignment_axioms.txt`: target-specific Lean axiom dependency report.
- `independent_prefix_verification.txt`: independent MPFR prefix checks through
  `2^20` bits, including helper-test results and an explicit overall verdict.
- `independent_prefix_verification_2pow24.txt`: independent MPFR prefix checks
  through `2^24` bits. Both prefix reports are prefix evidence only, not
  full-file verification.
- `spectrum_certification_e2.txt`, `spectrum_certification_pi.txt`: finite
  spectrum witnesses and run statistics after guard removal.
- `bitstring_analysis_e2_2pow31.txt`, `bitstring_analysis_pi.txt`: large finite
  PMH, density, and gap analyses.
- `witness_count_curve.txt`, `witness_zeta_probe.txt`: finite numerical probes.
- `prime_position_bits.txt`: prime-position bit statistics.
- `pmh_verified_primes.txt`: 550 unique PMH witness records, primes 2 through
  3989. The Lean modules contain 595 entries because 45 verification entries are
  repeated. `scripts/verify_pmh_data.py` checks set equality and all 550 exact
  witness conditions.
- `mersenne_bits.txt`: 31 Mersenne-position checks for e−2.

Binary inputs are regenerated using `docs/reproducing-bits.md`; analysis commands
are in `docs/reproducing-analyses.md`. Runtime lines can vary by machine.
External AI reports omit local dataset paths and filenames, but can contain
dataset-derived label names and must be reviewed before publication.
