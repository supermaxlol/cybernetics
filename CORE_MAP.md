# Reader's Guide to the Core Library

This repository holds over 690 files and more than 3,400 Lean statements. Most of those files are supporting lemmas, bridges to textbook results, worked examples, and pre-registered empirical scripts.

You do not need to read all of them to check the main mathematical contribution. **Eight Lean files carry the central story.** This guide maps those eight files, explains what the main theorems prove (and what they do not), and shows how to verify the claims in 15 minutes.

---

## 1. The Central Question

Suppose an agent must stay inside a safe region forever. Its world is uncertain and can change over time:

* The agent does not know the exact law that generates its observations.
* At unknown times, the world switches to a new regime.
* Keeping capabilities alive costs scarce resources, and sensing also costs resources.
* New components arrive while the agent runs. Their hidden types must be inferred from observations, and older components may have to be retired when income drops.

The library asks: **when can a single policy keep such an agent viable forever, and where does that guarantee break?**

> **Note on scope:** Every Lean proof establishes a theorem about a mathematical model under stated assumptions. It does not prove that a real organism, firm, or AI system satisfies those assumptions. The five-organ architecture studied elsewhere in the repository is one testable hypothesis inside this broader framework—and most of its real-system predictions were falsified (see `README.md` and `analysis/`).

**Cross-cutting research foundation:** Reflexive Ontology and Institutional Evolution (ROIE) keeps actual material states, evidence, institutional recognition, normative legitimacy, and plural semantic versions distinct. See [`ROIE_FOUNDATIONS.md`](ROIE_FOUNDATIONS.md), `OpenWorldRecursiveViability/ROIE/ReflexiveOntologyMachine.lean`, `OpenWorldRecursiveViability/ROIE/ReflexiveOntologyMachineExample.lean`, `OpenWorldRecursiveViability/ROIE/JointStateRecursion.lean`, and `OpenWorldRecursiveViability/ROIE/ViabilityBridge.lean`. The active ontology and model code are state variables interpreted against the whole configuration; revision uses predicted and actual full states. The next state uses realized material outcomes and revised ontology/model values. Model viability transfers to a physical environment only with conservative safety and successor coverage. The finite example proves a reserve invariant through revision; robust invariants for substantive applications and a connection to the probabilistic OWRV infinite-survival theorem remain open.

**Externalized ledger state:** `OpenWorldRecursiveViability/ROIE/ExternalizedLedger.lean` formalizes a record linking a claim and relation to a value, evidence, provenance, authorizing actor, and ontology version. Governance proofs are required to append claim updates or advance the schema. Updates append to an audit history while replacing the current view for that claim; schema revisions preserve old records but make prior-version recognition stale until reconsidered. This proves persistence and version-sensitive recognition inside the model. It does not prove that evidence is true, governance is legitimate, the record is complete, or accumulated information creates economic power. The selected theorems are audited in `ROIE/ExternalizedLedgerAudit.lean`.

**Cybernetics-to-viability bridge:** `OpenWorldRecursiveViability/Cybernetics/IntegratedShip.lean` composes that reflexive state with the five organs, the compliance-adjusted Watcher, evidence review, a shared reserve, maintenance/depreciation, and scenario-catalogue revision. It separates a state-based storm forecast (estimated features plus a set of possible storms) from the storm that actually occurs. The controller and its predicted resource state receive only that forecast; actual resources use the realized storm and scenario. A forecast-net-flow assumption makes its reserve estimate conservative for every covered admissible outcome. The model requires every admissible storm to lie within the forecast's possibility set. A finite menu of decisions allocates upkeep, upgrades, and checking; the robust viability kernel filters out decisions that cannot keep the whole represented state safe under every admissible realized storm and scenario. Among the remaining decisions, the feedback rule chooses the one with highest supplied value. `feedback_policy_safe_forever` proves indefinite safety from a state in that kernel, while `feedback_policy_chooses_best_viability_preserving_decision` states the local choice guarantee. `forecast_reserve_is_conservative` proves the forecast reserve bound. `IntegratedShipAudit.lean` checks their axiom dependencies.

**Market execution layer:** `OpenWorldRecursiveViability/World/MarketMicrostructure.lean` begins to specialize this loop to a trading fund. It represents market scenarios with marks, spreads, bid depth, linear impact, volatility, correlation stress, margin and funding rates, and venue status. The one-period liquidity calculation caps immediate sell quantity by inventory and depth, lowers the executable bid for spread and own-order impact, and compares liquidation proceeds with collateral requirements. It proves executable proceeds cannot exceed marked position value under nonnegative price, spread, impact, and inventory assumptions; an offline venue yields no immediate proceeds; and positive buys/negative sells move the model mark in the corresponding direction. Robust reserve safety transfers to admissible realized states only under forecast-support coverage. The numerical example exhibits marked liquidity passing a reserve that executable liquidity fails. This is a static one-period abstraction: the impact rule, margin calculation, and scenario coverage still need empirical calibration, and volatility/correlation/funding stress currently distinguish forecast scenarios rather than changing the one-period formulas directly. `Audit.lean` checks the selected theorem axioms.

**Adaptive market dynamics:** `OpenWorldRecursiveViability/World/MarketDynamics.lean` embeds the fund in `RDS.DynamicAllocation`'s greatest robust viability kernel. A state contains current inventory, cash, collateral, funding room, market conditions, and a revisable belief/model value. Actions come from a finite menu, submit signed orders, and are screened for inventory, venue, depth, and affordability. Execution deducts spread/impact costs and draws only the cash shortfall from the funding line; the proof shows cash plus remaining funding room falls exactly by execution cost. The realized market event adds operating cash flow, charges positive-rate funding costs, applies own-order impact to the next mark, and revises the belief used for later forecasts. The feedback policy selects the highest-valued action among feasible actions that keep every forecasted successor in the viability kernel. Given forecast coverage, `feedbackPolicy_preserves_actual_viability` and `feedback_trajectory_stays_safe` establish conditional safety through every admitted realized event and across an infinite sequence. These are conditional mathematical guarantees: forecast coverage, the finite action menu, execution model, funding rule, and realized cash-flow bounds must be justified for any empirical fund. The selected theorem axioms are listed in `World/MarketDynamicsAudit.lean` and the root `Audit.lean`.

**Investor and resource capital cycle:** `OpenWorldRecursiveViability/World/FundCapitalCycle.lean` adds an explicit investor response to the fund's recorded performance, investor payments due, mandatory baseline upkeep, optional capacity expansion, and depreciation. A feasible action must cover the specified upkeep floor and the return currently due; expansion and any extra maintenance compete for the remaining budget. Its risk budget is executable liquidity left after protecting the reserve, upkeep, expansion, and investor payment. The model proves that, with those obligations and the action's risk requirement held fixed, more executable liquidity cannot make that risk requirement less affordable. The viability kernel adds the stronger repeated-horizon check: every modeled successor must remain viable. The risk measure itself must be supplied as an upper bound on the action's modeled loss. The response from track record to new subscriptions is an explicit, monotone application assumption, not an empirical finding; actual returns, investor withdrawals, and market scenarios still need calibration. Capacity and baseline upkeep are currently aggregate quantities, not resource-by-resource budgets. This is a one-fund capital-reproduction layer, not yet a decentralized network of funds. Its selected axiom audit is in `World/FundCapitalCycleAudit.lean` and the root `Audit.lean`.

**Decentralized shared-fund layer:** `OpenWorldRecursiveViability/World/DecentralizedFund.lean` adds one common treasury with participants' local orders and weighted votes represented in a joint plan. A plan needs quorum approval and an upfront budget that leaves the protected reserve untouched. Modeled income can be below costs in a storm: the viability kernel accepts that plan only when every forecasted successor still has executable liquidity, satisfies obligations, and remains in the kernel. `reserveHeadroom` is treasury above the protected floor; `reserveHeadroom_mono` proves that a larger treasury increases this cash risk budget one-for-one. `feedbackPolicy_drawdown_within_headroom` and `feedbackPolicy_actual_drawdown_within_headroom` prove the chosen viable plan's treasury drawdown cannot exceed that headroom for forecasted and covered realized events. `feedback_trajectory_reserve_above_floor` carries the floor guarantee across covered realized events. The transition updates member positions and the market after the aggregate order, revises the fund's belief, and contains no subscription, donation, or token-issuance term. This builds on `MarketDynamics` and complements `FundCapitalCycle`. Trading and fee income remain supplied model functions, so the math does not establish that returns replenish reserves after losses; perpetual viability may require future profitable states or more conservative choices. The quorum predicate is a governance rule, not a secure distributed consensus protocol. This layer also remains separate from the discounted long-run optimizer. A stricter optional break-even predicate and its treasury monotonicity theorem are included. Selected theorem axioms are listed in `World/DecentralizedFundAudit.lean`.

This closes the structural connection between cybernetic feedback and reflexive viability inside the formal model. It does not establish that the forecast support covers real-world storms, or that measurements or the ontology are adequate; those remain assumptions requiring evidence. `IntegratedShip` itself optimizes the supplied one-step value over its current finite decision menu, subject to safety; a separate discounted theorem now handles long-run objectives for finite state abstractions.

**Generative seed and long-run investment rule:** `OpenWorldRecursiveViability/Cybernetics/GenerativeSeed.lean` makes the seed explicit as a current configuration plus inherited work/history. It separates a forecast from the realized outcome, revises from predicted and actual configurations, updates the inherited state from the decision and outcome, and requires revision to preserve the material result that actually occurred. The application must still specify and prove what history the inherited state retains. The recursion interface itself is fixed at this formal level; a revisable model or ontology can live in the configuration, while changing the revision algorithm requires a higher-level model. `LongRunViablePolicy.lean` reuses the ROIE discounted minimax result inside the existing robust viability kernel. For a finite state/action/outcome abstraction, it proves that the stationary policy minimizes worst-case discounted lifetime cost among history-dependent policies whose actions preserve the kernel. Equivalently, if stage cost is negative reward, it maximizes guaranteed discounted lifetime reward while preserving modeled safety at every step. The rule generates different continuations from different inherited states and outcomes; it does not prescribe one fixed path. Its assumptions are a sufficient state representation (including any history that affects future choices), nonempty admissible outcomes, finite state/action/outcome sets, and a discount factor in `[0, 1)`. The decision menu must explicitly include hold, maintenance, upgrade, rollback, or other choices that the application wants the policy to consider. It has not yet been instantiated for the real-valued `IntegratedShip` or market state, nor does it validate forecasts, payoffs, or safety assumptions.

Its Bellman equation is

\[
V^*(x)=\min_{a\in A_{\mathrm{viable}}(x)}\;\max_{\xi\in\Xi(x,a)}
\left[c(x,a,\xi)+\beta V^*(F(x,a,\xi))\right].
\]

Here `x` is the complete current state, including inherited history or a sufficient summary of it; `a` is a feasible decision that keeps every modeled next state viable; `ξ` is an admissible outcome; `c` is the supplied stage cost; and `β` discounts future costs. The next state contains both the revised configuration and updated inherited record. The formula returns a state-dependent rule, not one prewritten life path: each outcome changes the next state, so later choices can differ.

---

## 2. The Eight Core Modules

Read these files in order if you want the full arc from basic definitions to the infinite-horizon theorems.

| Order | File | Plain-language role | Headline theorem(s) |
|---|---|---|---|
| 1 | `OpenWorldRecursiveViability/Core/RecursiveViability.lean` | Defines viability kernels and controlled invariant sets for deterministic dynamics. | `recursive_iff`, `feedback_suffices`, `leave_doomed` |
| 2 | `OpenWorldRecursiveViability/Core/OpenWorldViability.lean` | Treats the unknown world class as hidden state and separates architectures from the general framework. | `uviable_iff`, `sandwich`, `necessary_up`, generic witness criterion `fiveOrgan_refuted`; the explicit open-world incompleteness result is in `Architectures/FiveOrgan/OpenWorld.lean` (`open_world_incomplete`) |
| 3 | `OpenWorldRecursiveViability/Resources/AnytimeDetect.lean` | Builds a weighted Shiryaev–Roberts detector for history-dependent observations, with anytime false-alarm control. | `fa_anytime`, `bad_anytime` |
| 4 | `OpenWorldRecursiveViability/Resources/OpenWorldUnified.lean` | Joins unknown post-change laws, multi-step belief inference, state-reacting component arrivals, and retirement in one agent model. | `multistep_beats_onestep`, `retire_necessary`, `unified_open_world`, `inst_open_world` |
| 5 | `OpenWorldRecursiveViability/Resources/GrandUnified.lean` | Adds observation-adaptive two-stage sensing, multi-attempt confirmation, and optimal choice of component cap and sensing period. | `multiPost_bound`, `srAttempt_bound`, `grand_unified_open_world`, `optimal_design` |
| 6 | `OpenWorldRecursiveViability/Resources/ChernoffLower.lean` | Proves a matching finite-sample and asymptotic Chernoff–Stein converse for every randomized batch or sequential rule. | `chernoff_opt_exists`, `chernoff_lower_batch`, `chernoff_lower_seq`, `chernoff_exponent_tight` |
| 7 | `OpenWorldRecursiveViability/Resources/InfiniteSurvival.lean` | Constructs the Ionescu–Tulcea measure on infinite trajectories `ℕ → Ω` and proves uniform infinite-horizon survival (`≥ 1 - ε`). | `trajLaw_prefix_integral`, `infinite_survival_of_prefix_bound`, `exists_policy_forall_env_infinite_survival` |
| 8 | `OpenWorldRecursiveViability/Resources/InfiniteSurvivalSharp.lean` | Upgrades to a history-reactive post-change adversary, gives an explicit non-vacuity witness under stated environment restrictions, and proves selected failure boundaries. | `exists_policy_forall_fully_reactive_env_infinite_survival`, `concrete_infinite_survival_instance`, `vanishing_separation_blowup`, `finite_binning_blind_pair` |

**Optional companion (resource economics):** `OpenWorldRecursiveViability/Resources/UpkeepConvexFormula.lean` proves an exact viability kernel for arbitrary convex, non-decreasing upkeep without decay (`convex_iff`), and builds counterexamples showing greedy optimality fails for concave upkeep (`concave_greedy_fails`) and for convex upkeep with positive decay (`convex_decay_greedy_fails`).

---

## 3. Dependency Chain

```
RecursiveViability
  ├── OpenWorldViability (hidden world class, testable architectures)
  └── AnytimeDetect ──► OpenWorldUnified ──► CompositeNoisy ──┐
            │                                                  ├──► GrandUnified ──► InfiniteSurvival ──► InfiniteSurvivalSharp
            └──► TwoStageSense ──┬──► AdaptiveForever ────────┘                                                  ▲
                                 └──► ChernoffLower ─────────────────────────────────────────────────────────────┘
```

Notice that `InfiniteSurvival.lean` and `InfiniteSurvivalSharp.lean` depend only on targeted Mathlib imports, not on monolithic `import Mathlib`.

---

## 4. Reading the Main Theorem Carefully

The headline result in `InfiniteSurvivalSharp.lean` is:

$$\exists \pi, \quad \forall E \in \mathcal{E}, \quad \mathbb{P}_{\pi, E}\!\left(\text{survive forever}\right) \ge 1 - \varepsilon.$$

Pay attention to the quantifiers and to what each part of the environment `E` can do:

1. **One policy for the whole class.** The policy $\pi = (A_i, W_i)$ is fixed once from the class parameters $(\varepsilon, p_{\min}, s, \beta, T_i)$. It never inspects the hidden environment `E`.
2. **Each environment induces its own infinite-trajectory measure.** Given `E`, the theorem builds the Ionescu–Tulcea probability measure `trajLaw` on `ℕ → Ω` from `E`'s step-by-step transition law.
3. **Three distinct forms of uncertainty in `E`:**
   * *Pre-change law `E.μ`:* can depend on the full past observation history at every step, as long as it stays below the positive envelope `qs` (`E.μ i h ω ≤ qs i h ω`). This class is uncountable.
   * *Post-change adversary `E.advPost` (in `InfiniteSurvivalSharp.lean`):* at the exact change instant of epoch `i`, reads the full realized observation history up to that step and picks any candidate regime `θ₀ ∈ Θ`; that regime stays fixed for the epoch while the observation channel can continue reacting to history. (In `InfiniteSurvival.lean`, the earlier version used an epoch-indexed sequence `E.θ₀ : ℕ → Θ`; `InfiniteSurvivalSharp.lean` strictly generalizes its choice at change instants.)
   * *Component arrival adversary `E.adv`:* reacts to the agent's current physical state and clock (`OSt Z → Option Z`), subject to offering components inside the belief-invariant set `Cb C`.
4. **Conditional physical safety.** The theorem's probability bound concerns the observation event `SurviveForever`. Given a separately supplied physical model, belief-safe sets, policy, resource/jump bounds, and initial-state certificate, every trajectory in that event stays inside `Ko` at every step of every epoch: error stays within `X`, reserve stays non-negative, active components stay safe, and hidden newcomer types are tracked by belief updates alone. The theorem composes detection with a safety certificate; it does not construct that certificate for an arbitrary physical system.

### Selected Obstruction Results (Not a Complete Converse)

`InfiniteSurvivalSharp.lean` proves several informative failure examples and lower bounds. They do not give a complete classification of every hypothesis for every alternative policy:

* **Finite alphabet and positive separation (`β < 1`):** If `μ = ν`, every sequential rule has error at least `1/2` (`zero_separation_floor`). As overlap `ρ → 1⁻`, any adaptive policy needs at least $\log(1/(2\varepsilon)) / (2\log(1/\rho)) \to \infty$ observations (`vanishing_separation_window_lower`, `vanishing_separation_blowup`).
* **Finite candidate set with positive prior floor (`pmin > 0`):** On countable `Θ = ℕ`, every summable prior approaches `0` (`countable_prior_floor_vanishes`), so no fixed window can uniformly bound the miss penalty (`countable_prior_window_unbounded`).
* **Resource and jump budgets:** A negative matched block surplus exhausts reserve even with zero detection delay (`reserve_deficit_breaks_viability`). A demand rise exceeding tolerance breaks viability even at fixed blind delay (`jump_exceeds_tolerance_breaks_viability`).
* **Countable observation alphabets (`ℕ`):** Any finite binning `φ : ℕ → Fin K` preserves probability mass and envelopes, extending infinite survival whenever binned separation stays below `1` (`binned_infinite_survival`). Conversely, every fixed finite binning maps at least two distinct positive laws on `ℕ` to the exact same binned law, defeating every detector reading through `φ` (`finite_binning_blind_pair`).
* **Non-vacuity:** `concrete_infinite_survival_instance` exhibits an explicit numerical witness (`Ω = Bool`, `Θ = Fin 2`, `q = 9/16`, `β = 15/16`, coupled to the boom/bust agent with 2-step belief inference and cap shrinking `3 → 1`). It quantifies over a restricted, nonempty class of environments: pre-change probabilities stay in `[7/16, 9/16]`, post-change channels are the specified pair, and arrivals meet the stated type constraints. For example, the class contains constant pre-change probability `1/2`, constant post-change regime `0`, and no arrivals. The witness removes unspecified model parameters beyond `ε`; it is not assumption-free.

---

## 5. How to Verify the Repository Independently (15 Minutes)

1. **Check the Lean toolchain and build the core modules:**
   ```bash
   lake build OpenWorldRecursiveViability.Resources.InfiniteSurvival
   lake build OpenWorldRecursiveViability.Resources.InfiniteSurvivalSharp
   ```
2. **Build the entire library and check axioms:**
   ```bash
   lake build
   lake env lean OpenWorldRecursiveViability/Audit.lean > /tmp/audit_check.txt
   grep -c "sorryAx" /tmp/audit_check.txt   # expect 0
   ```
   Every audited statement depends only on Lean's three standard axioms: `propext`, `Classical.choice`, and `Quot.sound`.
3. **Inspect the theorem statements directly:**
   * Infinite-trajectory measure & finite-prefix bridge: `InfiniteSurvival.lean` (`trajLaw`, `trajLaw_prefix_integral`, `infinite_survival_of_prefix_bound`).
   * Main reactive-adversary theorem, concrete instance, and sharpness boundaries: `InfiniteSurvivalSharp.lean` (`exists_policy_forall_fully_reactive_env_infinite_survival`, `concrete_infinite_survival_instance`, `vanishing_separation_blowup`, `finite_binning_blind_pair`).
   * Matching Chernoff converse: `ChernoffLower.lean` (`chernoff_lower_seq`, `chernoff_exponent_tight`).
   * Endogenous design & multi-attempt confirmation: `GrandUnified.lean` (`grand_unified_open_world`, `optimal_design`).
4. **Read the standalone mathematical paper:**
   See `paper/owrv_infinite_survival.tex` (and `paper/README.md`) for a self-contained mathematical presentation with a complete cross-reference table to Lean identifiers.

---

## 6. Where Everything Else Lives

* `OpenWorldRecursiveViability/Upstream/` — 379 modules ported from `google-deepmind/formal-papers` (`PaperLib`) and `TauCetiProject/TauCeti` under Apache-2.0, with per-file source mapping in `THIRD_PARTY_NOTICES.md`. They are audited in `Audit.lean` but are not part of the eight-file core story above.
* Four bridge files (`Core/ContinuousViabilityBridge.lean`, `Resources/GeneralSpaceSurvival.lean`, `World/MarkovGameViabilityBridge.lean`, `Classical/UpstreamClassicalBridges.lean`) connect the ported results to `OWRV.*` viability kernels, infinite survival, Markov-game viability, and the classical systems.
* `OpenWorldRecursiveViability/Core/` — abstract viability kernels, partial observation, undecidability (`ViabilityUndecidable.lean`).
* `OpenWorldRecursiveViability/Resources/` — capacity economics, upkeep kernels (`UpkeepConvexFormula.lean`), detection, and infinite survival.
* `OpenWorldRecursiveViability/World/` — world-class uncertainty, identification limits, coding (`McMillan.lean`).
* `OpenWorldRecursiveViability/Architectures/FiveOrgan/` — the five-capacity architecture as one specific testable hypothesis (not assumed by the core framework).
* `OpenWorldRecursiveViability/CrossScale/`, `Statistics/`, `Dynamics/`, `Information/`, `Classical/` — coarse-graining, concentration inequalities, and formalized textbook bridges.
* `analysis/` and `data/` — pre-registered simulations and real-system tests, including all negative results.
