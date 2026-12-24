# Research and Public-Release Workflow

## Purpose and source of truth

Research and publication are separate activities with separate working trees.

- **Research branches and managed worktrees** are where conjectures, failed
  approaches, experiments, and unfinished proofs live. Branch names use
  `research/<topic>` or `vibe/<topic>`.
- **Private `main`** is the integration branch and source of truth for the next
  public release. It receives only work that has passed the promotion checklist
  below. It is not a dumping ground for unreviewed experiments.
- **Public `main`** is a curated downstream history. Research is never performed
  directly in its checkout. Corrections and enhancements arrive as new public
  commits; public history is not rewritten.

Large binary artifacts, caches, virtual environments, symlinks, personal notes,
and private review drafts are never promotion candidates.

## 1. Start and conduct research

1. Create an isolated branch/worktree from the current private `main`. With
   Mistral Vibe, use its managed-worktree workflow and retain the claim/holder
   record while the worktree is active. With the Git CLI:

   ```bash
   git worktree add -b research/<topic> <managed-worktree-path> main
   ```

2. Give each concurrent build its own `.lake/build` directory. Dependency
   packages may be shared read-only, but mutable build artifacts must never be
   shared across worktrees; concurrent Lean builds can otherwise delete or
   replace one another's `olean` files.
3. Record the hypothesis, evidence label, planned falsification check, and
   expected files. Keep exploratory material in the research worktree.
4. Prefer small modules and scripts with understandable interfaces. Run builds
   and numerical checks on the author's workstation. Bold conjectures are
   welcome, but every claim must be labeled **[Formal]**, **[Definition]**,
   **[Proof]** (mathematical rather than Lean-checked), **[Known]**, **[Computational]**,
   **[Conjecture]**, **[Interpretation]**, or **[Corrected]** as appropriate.
5. Do not insert `sorry` or `admit` into a promotion candidate. Keep open
   assumptions in the opt-in `HolarchicAnalysis/OpenProblems.lean` module, not
   in the default root.

## 2. Promote research into private `main`

A research branch is ready for integration only when all applicable items pass:

- [ ] The exact claim and its limitations are written down.
- [ ] The default root and every added module build successfully.
- [ ] `python3 scripts/check_open_axiom_split.py` passes.
- [ ] `lake env lean scripts/AuditOpenProblems.lean` reports only the intended
      open dependencies; conditional reductions use standard logical axioms.
- [ ] Numerical scripts and independent cross-checks pass, with finite bounds
      and trust assumptions recorded.
- [ ] Kernel-checked and `native_decide` results are distinguished in the audit.
- [ ] `STATUS`, axiom, reproduction, and provenance documentation agree with
      the code and outputs.
- [ ] Privacy, licensing, attribution, binary, symlink, and local-path scans pass.
- [ ] An independent reviewer has inspected the actual candidate and all
      blockers are resolved.
- [ ] `scripts/audit_public_sync.py` has been run and every relevant public-only
      or different-common file is classified in the private synchronization ledger.

Commit the reviewed research branch, integrate it into private `main` without
force-pushing or discarding unrelated work, and record the resulting source
HEAD. A merge commit is preferred when branch context is useful.

## 3. Generate a public candidate from private `main`

1. Start a new candidate branch from the **current public `main`**, not from an
   old release and not from the private root. This preserves public history and
   prevents accidental reintroduction of fixed bugs.
2. Write an explicit promotion manifest listing every added, modified, and
   deleted public file and the reason. Do not copy the private repository
   wholesale. Apply only the reviewed changes from the recorded private HEAD.
3. Classify synchronization differences before export:
   - **backport:** a public-only correction that must also enter private `main`;
   - **intentional curation:** private exploratory material deliberately omitted;
   - **synchronized:** the file is identical or the reviewed change is applied.
   Update the private synchronization ledger with the old and new public commits.
4. Exclude private notes, abandoned approaches, local paths, credentials,
   unclear third-party material, large binaries, caches, and symlinks.
5. Run the complete public gates in the candidate: clean build, all audits,
   Python syntax and numerical checks, regeneration checks when artifacts are
   affected, link/import checks, and independent review.

Useful reports:

```bash
python3 scripts/check_open_axiom_split.py
python3 scripts/audit_public_sync.py --public-root /path/to/public-candidate
```

## 4. Publish a public release

Publishing is a separate, explicitly authorized action.

1. Confirm the candidate and release notes are approved.
2. Add new commit(s) on top of public `main`; never force-push or rewrite prior
   public corrections.
3. Create an annotated version tag, push `main` and the tag, then verify the
   remote HEAD and a fresh public clone against the reviewed candidate.
4. Record the public commit and tag in the private synchronization ledger and update
   `PROVENANCE.md` with the exact private source HEAD and verification evidence.

Emergency corrections follow the same route in reverse order when necessary:
publish a new corrective public commit, then backport it to private `main`.
Do not conceal corrections by rewriting history.
