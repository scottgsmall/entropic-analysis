# Entropic Analysis

A curated public edition of Scott G. Small's research on measure-theoretic
entropy, prime spectra, and AI efficiency. The private research history remains
separate; see `PUBLISHING.md` and `PROVENANCE.md`.

## Contents

- **Core entropy:** intropy, extropy, conservation, atomic measures, real and
  complex entropy, and the plateau dichotomy.
- **Prime spectra:** formal reductions, finite Lean certificates, computational
  evidence, and negative results. **Infinitude for e and π remains open.**
- **AI efficiency:** finite task spaces, the extropy–Shannon bridge, accuracy,
  mutual information, refinement, and compute-cost metrics.

Negative results and corrections are part of the publication, not hidden in the
private history. See `STATUS.md` for the evidence labels and current claims.

## Build the Lean formalization

Requirements: Lean 4 via Elan and Lake. The exact toolchain and dependency
manifest are included.

```bash
lake exe cache get   # optional: download mathlib build cache when available
lake build HolarchicAnalysis
```

## Run the AI numerical cross-check

```bash
python3 -m venv scripts/.venv
scripts/.venv/bin/pip install -r scripts/requirements.txt
scripts/.venv/bin/python scripts/ai_entropy_toy_model.py
```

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
