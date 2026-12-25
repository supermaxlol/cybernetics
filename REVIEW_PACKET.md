# OWRV independent review packet (prepared 2026-12-16; CI verified)

Purpose: external mathematicians/engineers challenge assumptions,
novelty, dependencies and empirical interpretation — not merely
whether Lean compiles. Freeze anchors: baseline `baseline-2039`
(`adacdd4`, 2,039 audit entries, CI run `47635390411` green) and
the expanded code tag `expansion-3473` (`60820eb`). The tag's
first CI runs failed because its committed `AXIOM_AUDIT.txt` was
stale (2,039 rows versus 3,473 generated rows); the Lean build
and analysis checks passed. Corrective commit `9bfbd06` refreshed
that file, and [CI run `49812168443`](https://github.com/supermaxlol/OpenWorldRecursiveViabilityLib/actions/runs/49812168443)
passed both workflows. The subsequent documentation commit
`cc066dd` also passed [CI run `49814607697`](https://github.com/supermaxlol/OpenWorldRecursiveViabilityLib/actions/runs/49814607697).
The latest proof/code checkpoint is `1e9d691`; [CI run
`49827161620`](https://github.com/supermaxlol/OpenWorldRecursiveViabilityLib/actions/runs/49827161620)
passed the fresh Lean build and audit comparison, plus the analysis,
hash, and reproduction checks. The paper at that checkpoint compiled
to 15 pages in three LaTeX passes; 17 labels, 16 citation keys, and
24 appendix entries were checked (23 audited theorems and the
`trajLaw` source definition). Paper revision `cfddfe9` adds two TikZ
diagrams: the coupled model layers and the infinite-survival proof
path. It compiles to 16 pages in three passes with no unresolved
references, and [CI run `49838937220`](https://github.com/supermaxlol/OpenWorldRecursiveViabilityLib/actions/runs/49838937220)
passed both workflows on that commit. `expansion-3473` still points to
`60820eb`. The 3,473 audit rows are not a count of new or novel
theorems. No reviewer invitation has been sent.

Present count: 3,528 axiom-audit entries (2,112 original, 1,369 ported, 47 bridge).

## Canonical claim to review

`InfiniteSurvivalSharp.exists_policy_forall_fully_reactive_env_infinite_survival`:
one fixed detector schedule \(\pi=(As,Wf)\), chosen from the class
parameters and independently of \(E\), achieves
\(\Pr_{\pi,E}(\text{SurviveForever})\ge1-\varepsilon\) for every
environment in the stated envelope class (history-dominated
pre-change laws and a post-change regime chosen from the full history
once at each change instant; the regime stays fixed through that epoch,
while its observation channel can still depend on history). The physical-safety conclusion is conditional
on separately supplied model and certificate hypotheses. A concrete
restricted instance establishes non-vacuity; selected lower bounds and
counterexamples mark some failure boundaries. Full statement,
assumptions and quantifiers: `CENTRAL_THEOREMS.md` + `CORE_MAP.md` §4.

## Questions for reviewers

1. **Assumptions.** Are envelope/separation/prior-floor/resource
   assumptions stated tightly enough that the theorem is falsifiable
   as mathematics (not vacuously true or secretly inconsistent)?
   Is the concrete instance genuinely non-vacuous?
2. **Novelty vs prior art.** Position each core result against:
   Aubin viability theory; robust controlled-invariant/discriminating
   kernels (Rungger–Tabuada; Mitchell et al.); Wald/Chernoff–Stein,
   nonparametric e-detectors (Shin–Ramdas–Rinaldo), non-stationary
   post-change detection (Liang–Tartakovsky–Veeravalli); Nayebi's
   (2026) average-case selection theorems. Which OWRV statements are new, which are
   formalisations, which are bridges?
3. **Average-case results are separate.** OWRV does not claim that
   Nayebi-style average-case regret implies uniform survival over the
   OWRV environment class. The quantifiers and guarantees differ.
   Do not assess a regret-to-survival bridge as a result of this paper.
   If a future project proposes such a theorem, what support,
   continuity, margin, and summability conditions would it need?
4. **Five-organ status.** Is the distinction among
   `OpenWorld.open_world_incomplete` (adding an unmet novel demand),
   the generic witness characterization `fiveOrgan_refuted`, and
   necessity inside the stipulated five-demand capstone clear? Are
   any capacity-to-demand mappings circular or too strong?
5. **Empirical interpretation.** Given `FAILED_PREDICTIONS.md`
   (fixed upkeep falsified in cells; Brake/Watcher mappings fail
   in banks/firms/bacteria; worst-case ≠ average-case necessity),
   are the paper's empirical claims scoped correctly?
6. **Generality priorities.** Rank by importance×tractability:
   nonlinear convex upkeep with decay; general Tikhonov–Fenichel;
   MIMO internal model; Kuramoto N>2 stability; continuous-state
   viability without finite binning; unbounded novelty/component
   kinds. Which one first, and what would a proof attempt need?

## What reviewers receive

Repository at the current `main` head when the invitation is sent;
the proof/code checkpoint `1e9d691` passed the CI run linked above.
Provide `CENTRAL_THEOREMS.md`, `CORE_MAP.md`,
`paper/owrv_infinite_survival.tex`, `RELEASE_AUDIT.md`,
`FAILED_PREDICTIONS.md`, axiom audit (`Audit.lean` +
`AXIOM_AUDIT.txt` regeneration instructions in README).
Local build requires Lean v4.35.0 + Mathlib (lake-manifest pinned);
CI workflow is the reference build.

## Current editorial revision (2026-12-16)

The manuscript now includes a premise map translating the physical
certificate hypotheses into checkable model conditions, plus a
guarantee-by-guarantee comparison with
nonparametric and non-partitioned e-detectors, non-stationary and
distributionally robust change detection, and probabilistic controlled
invariance. It explicitly identifies the physical safety certificate
as a hypothesis rather than a synthesized result, and limits claims of
novelty to the stated model and risk criterion. The updated source
compiled locally to 17 pages in three `pdflatex` passes, with 21 labels,
19 active citation keys, and 24 appendix entries checked. The current
related-work section is a focused comparison, not an exhaustive
priority survey; independent novelty and proof review remain open.

## Success criterion

Reviewer report that either (a) confirms a coherent, novel,
correctly-scoped mathematical contribution with named gaps, or
(b) identifies a load-bearing flaw — either outcome is publishable
progress and will be recorded verbatim in the repo.
