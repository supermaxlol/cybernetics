# OWRV release audit — updated 2026-12-16

## Verified release state

- Baseline: tag `baseline-2039` at `adacdd4`, with 2,039 audit
  entries and green CI run `47635390411`.
- Expansion code: commit `60820eb` (403 files) tagged
  `expansion-3473`. The local Lean build completed 9,312 jobs;
  its audit emitted 3,473 rows, no `sorryAx`, and only the
  standard Lean axioms. The paper now has two explanatory diagrams,
  compiles to 16 pages in three passes, and has no unresolved
  cross-references. Paper revision `cfddfe9` passed both CI workflows
  in run `49838937220`.
- Subsequent editorial refinement adds a guarantee-by-guarantee
  literature comparison covering recent e-detectors, robust and
  non-stationary change detection, and stochastic controlled
  invariance. It clarifies that the physical safety certificate is
  assumed rather than synthesized and limits novelty claims to the
  stated model. A premise map now translates the physical hypotheses
  into conditions a modeler can check. The revised paper locally
  compiles to 17 pages in three `pdflatex` passes with 21 labels, 19
  active citations, and no unresolved references or LaTeX warnings; its
  current manuscript-level CI result is recorded against the pushed
  revision, separately from the Lean and analysis results above.
- CI on `60820eb` initially failed at the axiom-audit comparison:
  the checked-in `AXIOM_AUDIT.txt` still contained 2,039 rows,
  while `Audit.lean` emitted 3,473. Both CI build/analysis work
  completed; the failed check identified the stale snapshot.
- Corrective commit `9bfbd06` refreshed only
  `AXIOM_AUDIT.txt`. [CI run `49812168443`](https://github.com/supermaxlol/OpenWorldRecursiveViabilityLib/actions/runs/49812168443)
  passed both the Lean and analysis workflows. Use `9bfbd06` as
  the CI-verified head.
- Tag `expansion-3473` remains on `60820eb`; it is not itself
  the CI-green reference. The 3,473 rows are audit entries, not
  a count of novel results. The 380 `Upstream/` ports landed in
  the same commit as the core expansion, rather than the
  originally planned separate commit; source notices and
  attribution are present. No reviewer invitation has been sent.
- Present count: 3,528 axiom-audit entries (2,112 original, 1,369 ported, 47 bridge).

## Pre-freeze snapshot (historical)

The following working-tree inventory and pending-build notes were
written before commit `60820eb`; current verification is recorded
above. The detailed dispositions are retained as an audit trail.

Baseline (remote, frozen): `adacdd4`, tag `baseline-2039`,
2,039 audited statements, CI green (run 47635390411).
Recoverable snapshot of the original candidate tree (402 files,
excluding yeast data):
`sources/owrv-local-expansion-snapshot-2026-12-16.tar.gz`.
Local expansion: 17 status entries (3 modified, 14 untracked
incl. `CENTRAL_THEOREMS.md` added 2026-12-16). No submodules.
Dependencies: `.lake/packages` is a symlink to the backup
volume (`repro_cybernetics`) — build requires that volume
mounted; CI clones fresh and is the reproducibility path.
Secret scan over all entries below: **clean** (no keys/tokens).
Build: at snapshot time, `lake build` had been relaunched
2026-12-16 after remount and was still running (near-zero CPU —
IO-bound on the external volume). Lean dispositions were
conditional then; the final result is recorded above.

| # | Entry | What it is | Disposition |
|---|---|---|---|
| 1 | `OpenWorldRecursiveViability.lean` (M, +53) | Adds `InfiniteSurvivalSharp` + 47 `Upstream.*` imports | **Include iff build green**; import-name check is part of build |
| 2 | `OpenWorldRecursiveViability/Audit.lean` (M, +1,486) | Audit lines for expansion; 3,473 `#print axioms`, 0 `sorryAx` by grep | **Include iff** build + audit run green; publish count with scope (3,473 = working-copy audit list, not novel-theorem count) |
| 3 | `README.md` (M, 84 lines changed) | Claims updated to expansion (3,473 etc.) | **Repair**: numbers must match final audit output at commit time; do not push ahead of build |
| 4 | `CORE_MAP.md` (new) | Reader guide: 8 core modules, quantifiers, 15-min verify walkthrough | **Include now** (docs; claims spot-verified vs sources) |
| 5 | `CENTRAL_THEOREMS.md` (new, 2026-12-16) | Canonical theorem + 8-module map + boundaries + TEER link | **Include now** |
| 6 | `FAILED_PREDICTIONS.md` (new) | Catalogue of failed predictions, numbers copied from `analysis/` results | **Include now** (docs) |
| 7 | `THIRD_PARTY_NOTICES.md` (new) | Apache-2.0 per-file mapping for Upstream ports (PaperLib commit-pinned) | **Include now**; verify mapping completeness against `Upstream/` listing pre-push |
| 8 | `Classical/UpstreamClassicalBridges.lean` (240 lines) | Bridges upstream results to OWRV kernels | **Include iff build green** |
| 9 | `Core/ContinuousViabilityBridge.lean` (325) | Continuous-viability bridge | **Include iff build green** |
| 10 | `Resources/GeneralSpaceSurvival.lean` (367) | General-space survival extension | **Include iff build green** |
| 11 | `Resources/InfiniteSurvivalSharp.lean` (1,303) | Fully-reactive adversary + concrete instance + sharp boundaries (paper headline module) | **Include iff build green** — highest-value, highest-risk file; audit its `#print axioms` entries vs paper claims |
| 12 | `Resources/Redundancy.lean` (144) | Redundancy/buffering capacity model (paired with yeast-pairs draft) | **Include iff build green** |
| 13 | `World/MarkovGameViabilityBridge.lean` (397) | Markov-game bridge | **Include iff build green** |
| 14 | `Upstream/` (380 Lean files, 7.8 MB) | Apache-2.0 ports (PaperLib/TauCeti), headers preserved, paths remapped | **Isolate as its own commit** after core build passes; verify notices table covers every file; never mix upstream failures with OWRV failures in one count |
| 15 | `analysis/prospective_banks/` (1 draft md) | **Prospective** bank-failure prereg draft (FDIC 2026-10→2029-09, buffer-coverage × adaptation; prior B1 inversion disclosed) | **Include as DRAFT** (rename-freeze only on owner approval + SHA lock) — rare genuinely prospective test in this repo |
| 16 | `analysis/real_yeast_pairs/` (12 files; `data/` = 1.5 GB public SGA txt) | Pair-knockout study docs + bulk data | **Split**: include docs/prereg/lit-review/hash files; **isolate `data/` out of git** (add ignore rule or DATA-source note; hashes already in `FROZEN_*.sha256`) |
| 17 | `paper/` (tex + README) | Foundational paper draft | **Include**: compiles clean in three passes (16 pp, no unresolved references, two diagrams); cross-refs verified (111/117 `\id{}` present in Lean sources; misses are `sorryAx` mentions/repo strings; all 11 module files exist). Exclude build artifacts (*.aux/*.log/*.out) from the commit |

## Release gate (separate verified from incomplete)

1. Build green (full `lake build`) **and** audit run reproduced
   (`lake env lean …/Audit.lean`, 0 `sorryAx`, count matches
   README claim) — else fix or revert entries 1–3, 8–14.
2. Commit A (core): entries 4–7, 15 (docs/drafts), 16-docs,
   17-paper, + Lean entries that passed. Commit B (upstream):
   entry 14 alone, notices verified.
3. Tag `v2.0-expansion` (name TBD by owner) on the new head;
   `baseline-2039` remains untouched forever.
4. Push; CI must go green on the pushed head before any
   external review packet is sent (step 5 of consolidation).

Counts discipline: never publish 3,473 as a discovery count.
Report as: baseline 2,039 (tagged, CI-green) + expansion
N audited statements (scope: entries above), with the
classification table (known/formalised/new/empirical) from
README §Classification carried into the release notes.
