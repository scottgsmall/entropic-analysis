# Entropic Analysis

A curated public edition of Scott G. Small's research on measure-theoretic
entropy, prime spectra, AI efficiency, and distributed assignment. The private
research history remains separate; see `PUBLISHING.md` and `PROVENANCE.md`.

## Contents

- **Core entropy:** intropy, extropy, conservation, atomic measures, real and
  complex entropy, and the plateau dichotomy.
- **Prime spectra:** formal reductions, finite Lean certificates, computational
  evidence, and negative results. **Infinitude for e and π remains open.**
- **AI efficiency:** finite task spaces, the extropy–Shannon bridge, accuracy,
  mutual information, refinement, and compute-cost metrics.
- **Distributed assignment and measure-space design:** deterministic
  information bounds, normalized adoption algebra, an exact two-task example, a
  heuristic scheduler simulator, and a finite static mathematical theory. The
  simulator is computational evidence; the theory is not Lean-formalized or a
  dynamic optimizer.

Negative results and corrections are part of the publication, not hidden in the
private history. See `STATUS.md` for the evidence labels and current claims.

## Build the Lean formalization

Requirements: Lean 4 via Elan and Lake. The exact toolchain and dependency
manifest are included.

```bash
lake exe cache get   # optional: download mathlib build cache when available
lake build HolarchicAnalysis
```

## Run numerical cross-checks

```bash
python3 -m venv scripts/.venv
scripts/.venv/bin/pip install -r scripts/requirements.txt
scripts/.venv/bin/python scripts/ai_entropy_toy_model.py
scripts/.venv/bin/python scripts/distributed_assignment_example.py
scripts/.venv/bin/python scripts/test_distributed_assignment_simulator.py
scripts/.venv/bin/python scripts/distributed_assignment_simulator.py
```

The distributed-assignment controllers are heuristics. Included simulated-run
costs, ranking disagreements, and full-lifecycle limitations are documented in
`papers/distributed-task-assignment.md`.

## Regenerate the large bit expansions

The binary expansions are **not stored in Git**. Verified regeneration commands,
runtime warnings, and expected SHA-256 checksums are in
`docs/reproducing-bits.md`; commands for the included analyses are in
`docs/reproducing-analyses.md`.

## Licenses and attribution

- Code: Apache-2.0; see `LICENSE`.
- Documentation: CC-BY-4.0; see `LICENSE-docs`.
- Mathlib and other dependencies retain their own licenses.
- Existing author and AI-assistance attribution is preserved in source files
  and papers.

Citation metadata is in `CITATION.cff`.
