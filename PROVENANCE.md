# Provenance and Verification Record

## Release `v0.3.1` — provenance correction

This documentation/metadata-only release corrects the `v0.3.0` candidate-status
wording in new public history. It changes no Lean source, scripts, numerical
evidence, or curated research content. Public `v0.3.0` commit
`4966b793df6a1ab13e7d4cb7659a6cb97676277c` (tree
`4ca02f87a49f90405de49efea549c007f144ad20`) and annotated tag object
`b64c1d04ddc4f30edab3ef9e9487b25a6867d29b` remain unchanged. The exact
`v0.3.1` source is that public commit plus corrections to `PROVENANCE.md`,
`CITATION.cff`, and `lakefile.toml` only. Approval and publication identifiers
for the corrective commit are intentionally omitted from this file.

## Release `v0.3.0` — published and fresh-clone verified

Validated research content commit:
`ea7929c236308dee3c7a9adec4b17e5c6b5cd598` (tree
`9089ef30660ea8f5ae463e5a42d274645ee01b8b`). Release metadata commit:
`3833857aa0d11ddfd77491a5f291010cdc2b8c2c`. Private integration merge:
`270b66d64e8fabb2304f50b0a1439a7edab40f68`; the metadata commit and merge have
tree `4f35ad8bb718b20e539ec13f9fdad93f8a135640`. Private candidate-record
commit `92a9d9ad33165e008222e4ea1fbfa280916d46d0` (tree
`4c5efbed0dbc8b1e15cd6fe7c35b9624fad61e9f`) is the exact source HEAD for this
candidate. The exact source/content/metadata/integration/candidate-record
hashes in this record are approved release provenance; unrelated private
identifiers remain excluded. Scott approved exact staged tree
`4ca02f87a49f90405de49efea549c007f144ad20` and the release notes. Public commit
`4966b793df6a1ab13e7d4cb7659a6cb97676277c` (the same tree) and annotated tag
object `b64c1d04ddc4f30edab3ef9e9487b25a6867d29b` are published.

### Source snapshot (`v0.3.0`)

The `v0.3.0` release started from public
`329a43bcd7ef5f60252862b3711dd4d8268c7da5` (`v0.2.0`) and applied only the
explicit 11-addition/10-modification manifest from the recorded private source.
It has no deletions and does not copy the private root, private notes, research
plans, release-control records, caches, or exploratory history. Public commit
`4966b793df6a1ab13e7d4cb7659a6cb97676277c` has that base as its sole parent;
annotated tag `v0.3.0` has tag object
`b64c1d04ddc4f30edab3ef9e9487b25a6867d29b`.

The release adds deterministic distributed-assignment formalization, exact
examples, numerical and simulator evidence, and a finite static measure-space
design paper. Independent private content reviews and actual public-candidate
reviews report no remaining findings after revision. All technical candidate
gates passed. Scott approved the exact tree and release notes; public commit
`4966b793df6a1ab13e7d4cb7659a6cb97676277c` and annotated tag `v0.3.0` were
pushed. Fresh-clone verification matched HEAD/tree and passed a 3,147-job
zero-warning build, a 2,829-job opt-in build, identical audits, and all
numerical/static checks.

## Corrective record for `v0.2.0`

Public commit `329a43bcd7ef5f60252862b3711dd4d8268c7da5` and annotated tag
`v0.2.0` (tag object `6aadaa863d0f6316904121a78d8fc6d5baecb8ec`) were published.
The public `v0.2.0` copy of this file incorrectly said that release was still
pending. The `v0.3.0` commit corrects that record in new public history; it does
not rewrite or conceal the earlier commit. Private integration merge
`440047706164748d701ef99c360bee92a09fedcc` and the fresh-clone verification
recorded privately remain unchanged.

## Source snapshots (`v0.2.0` and earlier)

The `v0.2.0` public release started from public
`373adeff95661def3f2cf331a7df9e9d5864e1f9` and applied the explicit manifest
from integration candidate `28a9ac34988b5fb53d2a4f26d685e930d92741e8`.
Validated research content was
`1c1ac3df35bb6e4cbc0d8028491c8a483d69ea64`, with citation metadata commit
`d62a129ecac020bcae81df8557d1850a1c5c3139`.

The earlier `v0.1.0` curated edition was prepared from private committed HEAD:

```text
72090c030c8fae8f7352853fa5b5db47b65e30fd
2026-12-23T10:05:19-08:00
Add measure-theoretic AI training and inference efficiency
```

Only committed source snapshots were used. Uncommitted notes, review drafts,
local artifacts, and exploratory files were excluded and left untouched.

## Curation and history

The public repository has fresh, curated history with **no private ancestors**.
It contains selected formalizations, scripts, small text results, documentation,
and useful negative results. Private exploratory history, personal notes,
review drafts, invalidated claims, and large binary artifacts are not published.
See `PUBLISHING.md` for the curation policy.

Curation does not upgrade computational evidence into a theorem. In particular,
infinitude of the prime spectra of e−2 and π−3 remains open; see `STATUS.md` and
`docs/axiom-audit.md`. The distributed simulator is heuristic computational
evidence, and the measure-space design paper contains mathematical proofs that
are not Lean-formalized.

## Large-artifact integrity

The binary expansions are not stored in Git. Their regeneration code and expected
SHA-256 checksums are documented in `docs/reproducing-bits.md`.

| Artifact | SHA-256 | Regeneration comparison | Independent prefix check |
|---|---|---|---|
| `e2_bits_2pow31.bin` | `4bbf7f167d2c706cc4bd7f3e92fffc0d73069bcbae7e203180a83edc8ff3cea8` | Byte-for-byte match | MPFR `exp`; first `2^24` bits pinned |
| `pi_bits_2pow30.bin` | `6844f055cc3210451216eba15e456ab940b5b5a47b08cb42e7e891bc2ea7a7f8` | Byte-for-byte match | Classic Machin with directed MPFR rounding; first `2^24` bits pinned |

Byte comparison establishes reproducibility, not independent correctness of
every bit. Prefix checks cover only their stated `N` and trust MPFR correct
rounding; see `docs/reproducing-bits.md`.

## Verification evidence

### Private research for `v0.3.0`

- Full private build: 3,152 jobs; default-root open-axiom split passed.
- Open-problem and kernel-representative audits passed. The distributed audit
  covers all 42 named lemmas exactly once, with no `sorryAx`, native-decide, or
  open axiom.
- All 15 simulator tests and both numerical scripts passed. Four simulator
  scenarios completed, with heuristic and smaller-run ranking limitations
  recorded. Embedded code and output match their standalone files.
- Independent code, simulator, paper, measure-theory, and measure-application
  reviews report no remaining content findings after revision.

### Publication and fresh-clone verification for `v0.3.0`

- Clean curated build: **3,155 jobs with zero warnings**. The opt-in open-problem
  build completed 2,829 jobs. The default root contains 50 modules with no axiom
  declarations and no `OpenProblems` import.
- Main, open-problem, kernel-representative, and distributed audits passed with
  their intended trust boundaries. The distributed audit covers all 42 named
  lemmas and exactly matches the recorded output; no `sorryAx` appears.
- Python syntax, 27 prefix tests, 35 AI-harness tests, 15 simulator tests, 550
  exact PMH witnesses, both AI checks, and both distributed numerical scripts
  passed. Regeneration produced no extra tracked changes.
- The clean-archive post-export audit from exact source HEAD `92a9d9a` records
  270 source files, 119 public files, zero public-only files, 151 source-only
  files, 12 classified different common files, and 107 identical common files.
- Local Markdown links and Lean imports, UTF-8, privacy, credentials, licensing,
  and artifact scans passed. No symlinks, binary files, files over 1 MB, or
  packaging bytecode caches remain.
- Independent publication and synchronization reviews report no remaining
  findings after correction. Scott approved exact tree
  `4ca02f87a49f90405de49efea549c007f144ad20` and the release notes. Public
  commit `4966b793df6a1ab13e7d4cb7659a6cb97676277c` and tag object
  `b64c1d04ddc4f30edab3ef9e9487b25a6867d29b` are published; remote `main` and
  the peeled tag match. A fresh clone matched HEAD/tree and passed a 3,147-job
  zero-warning build, a 2,829-job opt-in build, identical audits, and all
  numerical/static checks.

## Licenses and attribution

Code is licensed under Apache-2.0 (`LICENSE`); documentation is licensed under
CC-BY-4.0 (`LICENSE-docs`). Existing module-level author and AI-assistance
attribution is preserved. Third-party dependencies retain their own licenses.
