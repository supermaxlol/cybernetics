# OWRV central theorems — consolidation phase (adopted 2026-12-16)

Frozen baseline: tag **`baseline-2039`** at commit `adacdd4`
(2026-12-06, 2,039 audit entries, CI green). The expanded code
landed in `60820eb` and is tagged `expansion-3473`. Its audit
snapshot was corrected in `9bfbd06`; CI run `49812168443` passed
both workflows on that head. Later checkpoints `cc066dd` and
`1e9d691` also passed CI runs `49814607697` and `49827161620`.
The `1e9d691` run passed the fresh Lean build, exact axiom-audit
comparison, and analysis/hash/reproduction job. The current docs head
was `ab62480`; the subsequent paper revision `cfddfe9` adds two
diagrams and passed [CI run `49838937220`](https://github.com/supermaxlol/OpenWorldRecursiveViabilityLib/actions/runs/49838937220).
Use `1e9d691` as the latest verified code/reference checkpoint;
`expansion-3473` remains on `60820eb`. The paper now builds to 16 pages
in three LaTeX passes without unresolved references. Its
appendix has 23 theorem entries in `Audit.lean` and one source
definition (`trajLaw`) not printed as a separate audit entry. The
3,473 audit rows include supporting and imported results; they
are not a count of novel theorems. The next phase is independent
review and generality assessment, not another theorem-count
expansion.

Present count: 3,528 axiom-audit entries (2,112 original, 1,369 ported, 47 bridge).

## Canonical theorem (the one-sentence theory)

> **There exists a single detector schedule \(\pi=(\mathrm{As},Wf)\) such that for
> every environment \(E\) in the envelope class \(\mathcal E\) —
> history-dependent pre-change laws dominated by envelopes
> \(q_s\), a history-reactive post-change adversary choosing
> regimes at change instants, and a state-reacting component
> arrival adversary — 
> \(\Pr_{\pi,E}(\text{SurviveForever}) \ge 1-\varepsilon\).
> Under the theorem's separately supplied physical-model and
> safety-certificate hypotheses, every trajectory in that event
> keeps the physical agent viable forever (error within band,
> reserve nonnegative, components safe, hidden types tracked by belief).
> (`InfiniteSurvivalSharp.exists_policy_forall_fully_reactive_env_infinite_survival`;
> concrete non-vacuous instance:
> `concrete_infinite_survival_instance`.)

Several load-bearing assumptions have explicit obstruction results:
zero or vanishing separation, loss of a uniform prior floor on a
countable candidate set, and selected resource/jump shortfalls. These
are proved failure examples and lower bounds, not a complete boundary
classification for every premise or every alternative policy. The
physical-safety conclusion is conditional on the separately supplied
model and certificate hypotheses in the Lean theorem. See
`CORE_MAP.md` §4 for the quantifiers and assumption map.

## The 8 core modules (dependency order)

| # | Module | Headline results |
|---|---|---|
| 1 | `Core/RecursiveViability.lean` | `recursive_iff`, `feedback_suffices`, `leave_doomed` — kernel = controlled invariant set |
| 2 | `Core/OpenWorldViability.lean` | `uviable_iff`, `sandwich`/`gaps_strict`, `necessary_up`/`sufficient_down`, `fiveOrgan_refuted` |
| 3 | `Resources/AnytimeDetect.lean` | `fa_anytime`, `bad_anytime` — weighted Shiryaev–Roberts, anytime false-alarm ≤1/A |
| 4 | `Resources/OpenWorldUnified.lean` | `multistep_beats_onestep`, `retire_necessary`, `unified_open_world`, `inst_open_world` |
| 5 | `Resources/GrandUnified.lean` | `multiPost_bound`, `srAttempt_bound`, `grand_unified_open_world`, `optimal_design` |
| 6 | `Resources/ChernoffLower.lean` | `chernoff_lower_batch/seq`, `chernoff_exponent_tight` — matching converse |
| 7 | `Resources/InfiniteSurvival.lean` | `trajLaw_prefix_integral`, `exists_policy_forall_env_infinite_survival` |
| 8 | `Resources/InfiniteSurvivalSharp.lean` | fully reactive adversary, concrete instance, `zero_separation_floor`, `finite_binning_blind_pair` |

Companion (resource economics): `UpkeepConvexFormula.convex_iff`
(exact kernel, convex upkeep without decay; greedy optimal iff
convex — sharp counterexamples otherwise).
Dependency chain: 1→2; 3→4→(CompositeNoisy)→5→7→8; 2 (TwoStageSense)
→ChernoffLower→8. Full quantifier-level reading: `CORE_MAP.md`.

## Generality boundaries (closed vs open, per README)

Closed: capacity kernels (zero slack; slack with/without decay;
affine/convex upkeep cases), delayed-Brake exact windows and
divergence, sequential-detection delay bounds (unbounded
horizon), internal-model feedback necessity (SISO), McMillan,
Routh–Hurwitz 2×2/3×3, EMA variance identity.
Open: nonlinear convex upkeep *with* decay (bracketed);
general Tikhonov–Fenichel; nonlinear Liouville; MIMO internal
model; strong converse for noisy probing; Kuramoto N>2 stability;
continuous-state/nonparametric viability without finite binning;
unbounded new component kinds. Exactly-five: refuted universally
(`fiveOrgan_refuted`); relative necessity only, per world class.

## Connection to TEER and the Shehzad Equation

- **OWRV** = viability kernel for agents: which policies keep a
  system reproducing itself under unknown, changing worlds.
- **TEER** (Theory of Endogenous Economic Reproduction,
  formula repo `ECONOMY.md`) = reproductive viability for
  economies: which states let productive capacity, ownership,
  claims and institutions reproduce themselves.
- **Shehzad Equation** \(S_{t+1}=T(S_t,\Gamma(S_t))\) (formula
  repo `Formula.lean`) = the shared skeleton both instantiate.
Consolidation milestone: instantiate OWRV machinery (kernel,
detection, capacity economics) *inside* the TEER/economic
state — shared theorems, not shared vocabulary (plan T12/M4).
