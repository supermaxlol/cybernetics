# OpenWorldRecursiveViabilityLib: machine-checked open-world recursive viability

**Looking for the data and results?** Start with the [empirical research index](EMPIRICAL_INDEX.md).
It links the studies, scripts, results and original data sources across the research repositories.

A Lean 4 + Mathlib library (Lake package `OpenWorldRecursiveViabilityLib`, import root
`OpenWorldRecursiveViability`, namespace `OWRV`). Its framework is Open-World Recursive Viability (OWRV): what an
agent must do to stay viable when it does not know which world it is in and the world can change. The five-organ
architecture is one testable hypothesis inside that framework, not an assumption of the library; most of its
real-system predictions fail (see below).

The library contains theorems about what a goal-directed agent needs to stay viable:
memory, a checker ("Watcher"), a brake (feedback with delay), a skin (bounded exposure), a
spotlight (limited attention), and how these combine. A second half asks when a coarse,
macro-level model can stand in for a fine, micro-level one (the cross-scale map φ), and gives
statistical tests of that, with their error rates proved.

**Methodological foundation:** [`ROIE_FOUNDATIONS.md`](ROIE_FOUNDATIONS.md) sets out Reflexive
Ontology and Institutional Evolution (ROIE). The Lean foundation separates material conditions,
evidence, recognition, legitimacy, and plural ontology versions. A first recursive model now puts
ontology and recognition-rule revisions inside the state transition:
[`OpenWorldRecursiveViability/ROIE/ReflexiveDynamics.lean`](OpenWorldRecursiveViability/ROIE/ReflexiveDynamics.lean).
It formalizes approval-gated revision, version coherence, and the path from current recognized
statuses to actions and from actions to new material conditions and evidence. The stronger
[`SelfModelRevision.lean`](OpenWorldRecursiveViability/ROIE/SelfModelRevision.lean) puts the active
executable theory itself in the evolving state: its ontology, recognition schemas, interpretation,
action, claim-update, and predicted transition functions can all be replaced through governance.
[`EndogenousModelSystem.lean`](OpenWorldRecursiveViability/ROIE/EndogenousModelSystem.lean) then
separates the internal model from the physical environment. The model chooses an action and predicts
what will happen; the environment produces the actual outcome and observation; the prediction gap
can inform a revision proposal. A toy proof shows a discrepancy triggering approval, a changed
model, and a corrected prediction on the next step
([`EndogenousModelSystemExample.lean`](OpenWorldRecursiveViability/ROIE/EndogenousModelSystemExample.lean)).
[`JointStateRecursion.lean`](OpenWorldRecursiveViability/ROIE/JointStateRecursion.lean) formalizes the
next correction: meanings, recognition, actions, predictions, and revisions are evaluated from the
complete joint state, and each step returns a complete next state. This removes a built-in
assumption that other components remain fixed while one changes. It allows cross-effects; any claim
that a particular variable causally affects another still needs a specified influence condition and
evidence for the target system.
[`ReflexiveOntologyMachine.lean`](OpenWorldRecursiveViability/ROIE/ReflexiveOntologyMachine.lean)
puts the active ontology and model code inside that joint state. The current model interprets the
whole state; prediction and actual realization produce whole next states; revision uses both and
installs the new ontology/model while retaining the material outcome from actual realization. The
interpreter and revision interface remain fixed at this formal level. An application-specific
invariant must be derived. [`ReflexiveOntologyMachineExample.lean`](OpenWorldRecursiveViability/ROIE/ReflexiveOntologyMachineExample.lean)
shows a prediction error revising both ontology and model, changing meaning, recognition, and action,
then correctly predicting the next outcome. Its finite-state invariant proves that the toy system
keeps at least four reserve units forever; a substantive invariant for a real application remains
to be derived.
[`RevisionCertificates.lean`](OpenWorldRecursiveViability/ROIE/RevisionCertificates.lean) separates
the environment's arrival condition from the proof that a revised model protects the realized
state. Its [worked example](OpenWorldRecursiveViability/ROIE/RevisionCertificatesExample.lean)
proves safety through a new model and ontology version every period when resource income covers the
growing requirement.
[`ViabilityBridge.lean`](OpenWorldRecursiveViability/ROIE/ViabilityBridge.lean) reuses
`GenerativeSelf.sim_sound` to show conditional transfer from model to physical environment: the
model's safe set must imply actual safety, and every allowed real successor must be covered by the
model. Approval does not supply this certificate. For repeated revisions, an inductive invariant
implies indefinite safety. The finite toy example has one; constructing a robust invariant for a
substantive application remains open. The existing probabilistic OWRV infinite-survival theorem is not yet coupled to this
revision process. The
[ROIE-specific axiom audit](OpenWorldRecursiveViability/ROIE/Audit.lean) covers the foundation and
the dynamic theorems, including illustrative models in
[`OpenWorldRecursiveViability/ROIE/CattleExample.lean`](OpenWorldRecursiveViability/ROIE/CattleExample.lean).
These examples demonstrate formal feedback mechanisms; they are not empirical evidence about real
markets or institutions. Declaration-by-declaration axiom results are recorded in
[`outputs/roie_foundations/VERIFICATION.md`](../../outputs/roie_foundations/VERIFICATION.md). The
ROIE audit is not yet part of the repository-wide release audit or CI.

**The long-run “seed” rule:** [`Cybernetics/GenerativeSeed.lean`](OpenWorldRecursiveViability/Cybernetics/GenerativeSeed.lean)
now represents each state as a current configuration plus inherited work/history. It separates the
forecast from the actual outcome, revises from prediction versus realization, updates the inherited
record from that event, and preserves the material result that actually occurred. The application
must specify and prove that the inherited record keeps every distinction needed for future choices.
[`Cybernetics/LongRunViablePolicy.lean`](OpenWorldRecursiveViability/Cybernetics/LongRunViablePolicy.lean)
joins that recursive model to the viability kernel and the discounted minimax policy developed in
the ROIE scenario work. In a finite state/action/outcome model, it proves that one stationary policy
minimizes worst-case discounted lifetime cost while restricting every decision to those that
preserve indefinite modeled safety. Replacing cost with negative reward gives the corresponding
guaranteed long-run return objective. Different inherited states and outcomes produce different
branches; the state-feedback rule is reapplied at each branch. The theorem is not yet instantiated
for the real-valued `IntegratedShip` or market states. A finite abstraction or an infinite-state
Bellman proof is still needed, as are real-world checks of transitions, rewards, and disturbances.
The action menu must include hold, maintenance, upgrade, and rollback choices if the policy is
expected to compare them.

**3,528 axiom-audit entries, 0 `sorryAx`, axioms used: only `propext`, `Classical.choice`, `Quot.sound`**
(see `AXIOM_AUDIT.txt`, produced by `#print axioms` on every
declaration listed in `OpenWorldRecursiveViability/Audit.lean`;
the count includes supporting and imported results, not just
novel theorems). The present split is 2,112 original entries.
It also has 1,369 ported entries. It also has 47 bridge entries.

**Start here (new readers and reviewers):**
* [`CORE_MAP.md`](CORE_MAP.md) — distills the 690+ file tree down to the **8 core Lean modules**, explains the exact quantifiers and assumptions, and gives a 15-minute verification walkthrough.
* [`paper/owrv_infinite_survival.tex`](paper/owrv_infinite_survival.tex) ([`paper/README.md`](paper/README.md)) — standalone mathematical paper built around `InfiniteSurvival.lean`, `InfiniteSurvivalSharp.lean`, `GrandUnified.lean`, `ChernoffLower.lean`, and `UpkeepConvexFormula.lean`, with a full cross-reference table to Lean identifiers.

## What the proofs show, and what they do not

Every theorem is a statement about a **mathematical model** under stated hypotheses. A
machine-checked proof means the conclusion follows from the hypotheses; it does **not** mean any
real system (an organism, a firm, a market) satisfies those hypotheses. Whether one
does is an empirical question the library does not settle. In particular:

* the organ theorems hold for the stylised dynamics in each file (linear brakes, binary Watcher
  decisions, finite Markov chains, hazard sequences, ...);
* `OpenWorld.lean` proves that "exactly five organs" is **not** a theorem: no finite organ list is
  complete for an open class of worlds; `OrganCount.lean` gives the relative statement for a
  closed one;
* the statistical modules (`RowConcentration`, `CrossScaleContrast`, `DiffContrast`,
  `RandomCount`, and the variance-adaptive `PoissonTail` … `BennettDiff`) prove error rates
  **given** a sampling model (data generated by a
  time-homogeneous Markov chain at the order used). `MarkovOrder`, `MarkovOrderK` and
  `FadingMemory` cover what happens when that order is wrong or the memory only fades.

`FiveOrganAgent` and `CanonicalAgent` are different capstones. The first combines five
*failure channels*, where memory appears twice (two-speed and history) and the Watcher does
not appear. The second combines the conceptual five organs: the two memory demands are merged
into one organ (a relabelling; survival is unchanged), and the Watcher gets its own demand.

Docstrings occasionally cite experiment notes (e.g. "S126", `notes/`). Those refer to a private
working folder that is not part of this repository; they are motivation only, and no theorem
depends on them. All pre-registered simulations and real-system tests are public, in `analysis/`
(see below).

## Framework: Open-World Recursive Viability

The library is organised around one question: when does an agent stay viable in a class of worlds it does
not fully know? The state is z = (x, e, B, R, C): physical state, environment, belief, resources and
capacities. The world class is a hidden coordinate. The **five-organ architecture is one testable hypothesis
inside this framework, not its assumption.** `OpenWorldViability.lean` proves:

* not knowing the world class is the same as hidden state, so the belief-kernel result applies
  (`uviable_iff`);
* a world that may switch class every step ⊆ a fixed unknown class ⊆ a known class, and both inclusions are
  strict (`sandwich`, `gaps_strict`). The first gap is where memory pays (a stationary world can be
  learned), the second where sensing before commitment pays;
* necessity of an architecture transfers from milder to harsher worlds, sufficiency only the other way
  (`necessary_up`, `sufficient_down`); in a benign world nothing non-trivial is necessary, in a hostile one
  nothing is sufficient;
* `FiveOrgan S organ` (each of five capacities, read off the state, is necessary in world `S`) is refuted by
  one viable state lacking one organ (`fiveOrgan_refuted`). The real-system tests below are tests of this
  hypothesis under hand-mapped capacities.

Further modules extend the framework:

* **Kernel bridges** (`KernelBridges.lean`): a deterministic kernel is the set of states with an infinite safe
  run (`kern_iff_run`). The drift and resource thresholds are exact kernels of `Sys` instances
  (`drift_kern_iff`, `resource_kern_iff`), and independent coordinates give product kernels (`prod_kern`).
* **Capacity has a price** (`CapacityCost.lean`, `EdgeCapacity.lean`): when correction draws on a reserve,
  the upkeep of full correction is necessary (`upkeep_necessary`), even if capacity can be bought
  (`reconf_upkeep_necessary`). With fixed capacity the kernel is all of `K` or empty (`kern_eq`), so the reserve
  only delays failure. Buyable capacity enlarges the kernel (`reconfig_enlarges`) and makes the reserve decisive
  (`reserve_decides`). With no decay and zero income slack, `R − κe + pρ` never increases (`potential_le`). Hence
  `p(v − ρ) ≤ R + κ(X − e)` for every buying plan (`capacity_necessary`), and this condition is exact within
  one step of the edge (`edge_kern_iff`).
* **The sandwich in probability** (`ProbSandwich.lean`): with a finite prior over world classes no strategy beats
  knowing the world (`pStrat_le_known`). A switching-viable state survives with probability 1
  (`switching_one`). In the blind world, identifying the world is worth 1/2 (`blind_gap`).
* **Noise inside each world** (`HazardMixture.lean`, `IdentifyValue.lean`): survival is the prior mixture of
  per-world survival curves. A summable hazard in every world keeps survival ≥ 1 − ε (`mix_budget`). A
  strategy whose hazard stays ≥ c > 0 in a set of worlds eventually loses that set's whole prior weight
  (`lose_world`, `committed_loses`). An agent that identifies the world beats every committed strategy by more
  than the least weight a committed strategy loses, minus ε and δ (`identify_value_all`, `match_example`).
* **The cost of identification** (`LearnCost.lean`): learning costs hazard during a probing phase. Learning beats
  every committed strategy when its loss is below the weight committing gives up (`learn_beats`), and loses when it
  costs more than a committed strategy loses (`commit_beats_learn`). In the two-world example the threshold is exact:
  learning eventually wins if the probing hazard c₀ < 1/2, and committing wins at every horizon if c₀ > 1/2
  (`match_threshold`); at c₀ = 1/2 committing is never worse (`match_threshold_edge`).
* **Over-adaptation** (`OverAdaptation.lean`): capacity bought for a drift that later drops, and that cannot be
  sold, keeps costing upkeep. Full adaptation then dies whenever its upkeep exceeds income, although it looks fine
  over a short horizon; adapting only to the later drift dies when the first phase overflows the headroom; a partial
  amount in between survives (`interior_optimum`), and a sooner switch needs less of it. If the capacity could be
  cut at the switch, full adaptation would survive (`reversible_reserve`). Whether a switch is likely is not modelled.
  The cells tested in claim 9 below switch unneeded capacity off, which is the reversible case.
* **Inducible capacity** (`InducibleCapacity.lean`): switching capacity off when demand is low, at the price of a
  latency to switch it back on. Each policy (always on, or inducible) can be the only one that survives.
* **Five features, five functions, or exploited** (`ReflexiveFive.lean`): for any system, outside the viability
  kernel every policy has an admissible run that leaves the safe set (`exploited`). In the coupled model, with
  exposure, hidden drift, overload, delay and change all present, every configuration lacking a function is not
  viable (`all_features_all_functions`); switching one feature off frees the matching function, and the rows are
  not one-to-one (`rows_not_one_to_one`). One linear worst-case model: consistent and non-vacuous, not a law.
* **Learn once** (`LearnOnce.lean`): viability is monotone in the world's features: a configuration viable in a
  world is viable in every easier one (`viable_mono`), so the full five built for `hostile` survive every
  admissible easier world (`five_everywhere_easier`). Only inside the feature family.
* **Theatre** (`Theatre.lean`): a monitor the policy ignores reaches exactly the bare system's states; with full
  observation a monitor never changes the kernel (`full_obs_kern`); with partial observation it can be necessary
  (`partial_obs_monitor_needed`). A Watcher's value comes from hidden state.
* **The gradient is the budget** (`Gradient.lean`): with a zero budget only the empty configuration can be
  viable; the hostile world is survivable iff income ≥ 1/2, and with a Carnot budget iff
  T_h/T_c ≥ Q/(Q − 1/2) (`hostile_min_gradient`). The Carnot cap is a physics input, assumed.
* **What a Watcher is worth** (`WatcherKL.lean`): a stale code costs exactly KL(p‖q) per step (`excess_eq_kl`);
  a Watcher with cost c and detection delay d is worth having iff c < (T − d)·KL (`watcher_worth_iff`); no shift,
  no Watcher. `WatcherTest.lean` proves the detection side for a fixed-length likelihood-ratio test: false alarm
  ≤ e^{−L} (`false_alarm`), miss ≤ e^{L/2}·BC^d with BC < 1 after any shift (`missed_detection`, `bc_lt_one`,
  `miss_eventually_small`), E[llr] = d·KL (`llr_mean`), and the Watcher is worth it iff c < (1 − β)(T − d)·KL
  (`test_worth_iff`, `worth_of_test`). `WatcherSequential.lean` proves the delay bound for the sequential test
  (alarm at the first crossing of L): Wald's identity (`wald`), expected delay × KL ≤ L + M with M one step's
  largest log-ratio (`delay_bound`), Ville's false-alarm bound e^{−L} (`false_alarm_seq`), so with L = log(1/α)
  the delay is d ≈ log(1/α)/KL (`alpha_test`) and c < T·KL − log(1/α) − M suffices (`worth_of_sequential`).
  The recursive definitions are the explicit expectations over outcome sequences `Fin k → Ω` with product
  weights: the alarm recursion is the probability of crossing L within k steps (`alarmP_eq`), and the step
  recursion is E[min(τ, k)] (`steps_eq`).
* **Spending more is not surviving better** (`MaxSpend.lean`): an affordable extra Brake kills a viable
  configuration in the undelayed world (`spend_more_dies`). The model does not imply maximum entropy production.
* **Stacking and nesting** (`Stacking.lean`, `StackClosure.lean`, `Nesting.lean`): towers of implementing levels
  keep verdicts; with finitely many organ kinds a build rule stabilises after at most |Org| levels
  (`stabilizes`); under the rule "slow memory below gives skin above", a missing organ propagates upward. The
  build rule is a hypothesis, not derived from biology.

Adaptive (optional-stopping) Bayesian identification and uncountable `[0,1]` world classes (exact impossibility and `ε`-net identification) are covered in `AdaptiveIdentify.lean`. The capacity kernel with income slack is exact for fixed upkeep: without decay by a closed formula (`SlackFormula.lean`), with decay by an explicit optimal plan and dual certificate (`DecayValue.lean`; the greedy plan alone is not optimal, `DecayGreedy.lean`). With upkeep that grows with capacity, the kernel is exact for free buying or capacity at or above the drift (`UpkeepKernel.lean`), for affine upkeep without decay (`UpkeepFormula.lean`), and for arbitrary convex non-decreasing upkeep without decay via greedy optimality (`UpkeepConvexFormula.lean`, which also gives sharp counterexamples for concave upkeep and for convex upkeep with positive decay; nonlinear convex upkeep with positive decay remains bracketed). Below the edge at zero slack the kernel is exact (`ClimbKernel.lean`). See "Open questions" below.

## What can be claimed (status 2026-12-08)

**Proved or reproduced (statements about the model):**
1. A coupled five-capacity viability model with 3528 Lean-checked statements, 0 `sorry`, covering worst-case
   necessity in all 32 configurations, probabilistic survival and confidence bounds, information limits, the cost
   of identifying the world, exact capacity kernels at zero income slack, over-adaptation, the
   five-features/five-functions design principle in one model, monotonicity in world features, the energy budget,
   the information value of a Watcher, and stacking of levels; plus classical upstream results (Shannon-type
   limits, internal model principle in controller form, Liouville for linear flows, Kuramoto locking, Hurwitz's
   theorem, fast–slow tracking). At positive income slack the capacity kernel is exact for fixed upkeep: by a
   closed formula without decay (`SlackFormula.lean`) and by an explicit optimal plan with dual certificate
   with decay (`DecayValue.lean`). With upkeep that grows with capacity the kernel is exact when buying is free
   or capacity already covers the drift (`UpkeepKernel.lean`), and for affine upkeep without decay by the same
   closed formula with the answer cost raised by the upkeep slope (`UpkeepFormula.lean`); otherwise it is
   bracketed. A transition after a jump in demand is characterised for a given detection delay
   (`NoveltyTransition.lean`): earlier detection never hurts, and a system holding at its band edge tolerates no
   delay. Detection and survival are joined in one probability bound (`DetectSurvive.lean`, `ExpTail.lean`,
   `ChangePoint.lean`, `MultiChange.lean`): with a CUSUM detector running from time zero, `T` quiet steps and
   a survivable delay `W`, the probability of no false alarm, an alarm within `W` and survival is at least
   `1 − (T+1)e^{−L} − e^{L/2} BC^W` (`BC < 1` the Bhattacharyya coefficient of the two laws), and over several
   changes at least one minus the sum of the per-change terms. `AgentChain.lean` runs one agent through the
   changes without resetting its state: the state evolves through each quiet period, adaptation starts at the
   actual alarm state, and each epoch ends where the next begins; given an invariant-set certificate the same
   bound holds for the whole run, and the threshold can be set from a known bound `T ≤ T_max`.
   `DetectNecessary.lean` builds a case where buying capacity is required: demand rises past capacity, so every
   policy that does not buy capacity fails in finite time (`no_buy_fails`); an alarm after `n ≥ 1` steps can
   be rescued only if `μ + (n+1)γ ≤ X` (spare `μ`, excess `γ`, band `X`; `alarm_late`, `alarm_early`); and
   a chain of rising demands with purchases paid from saved reserve meets a time-varying certificate
   (`ncert`), so the joined bound applies (`nchain_survive`). A concrete instance with upkeep `κ > 0`
   meets every condition (`inst_cert`), and there the window `W = 2` cannot be widened (`inst_late`). This is a model result (i.i.d. finite
   alphabet, fixed block lengths, a false alarm counted as failure), not a claim about real systems.
   `ValueOfInfo.lean` shows that buying in advance does not replace detection when it is unaffordable in
   the world where nothing changes: if income there is below the upkeep of the capacity the other world
   needs (`g_A < c₁ w_B`), no action plan fixed in advance survives both worlds, even when the second
   world is identical to the first for any number of steps before it switches (`no_blind_plan`,
   `no_blind_plan_at`); an instance where both worlds are survivable with information is built
   (`instA_hold`, `instB_cert`, `inst_no_plan`). Every policy, of any form, that survives both worlds
   acts differently in them after the switch (`policy_must_differ`); in the instance both worlds use the
   same income rule `g(w) = 3/2 + 3w/4` and differ only in demand (`inst_policy`). `AnytimeDetect.lean` drops independence and the bound on the
   quiet period: observations may depend on the whole history, and a weighted Shiryaev–Roberts detector
   has false-alarm probability at most `1/A` over any horizon (`fa_anytime`) and joint failure at most
   `1/A + √(A(T+1)(T+2)) β^(W+1)` for a change at any time `T` (`bad_anytime`, `agent_anytime`).
   `AnytimeChain.lean` runs it through several changes with the agent's state carried forward: the
   probability that some epoch has a false alarm, a miss or an unsafe agent is at most the sum of the
   per-epoch terms (`chain_le`, `agent_chain`).
   `GrowState.lean` lets the state space grow: with decoupled components (any number) the kernel is the
   product of the component kernels (`kern_pi`); with one shared budget, `n` components costing `c` each
   on income `g` are viable iff `n c ≤ g` (`budget_empty`, `budget_full`); with interacting components
   the product of robust invariant sets is viable when the interaction stays within each one's tolerance
   (`compose`), and in a two-component instance interaction shrinks the viable set from the whole box
   to the origin (`weak_coupling`, `strong_coupling`). Components can also be added while the agent runs
   (the state is a list that grows): if every possible newcomer starts viable, the kernel is the lists of
   viable components, and one unmanageable possible newcomer makes nothing viable (`grow_kern`,
   `grow_doomed`). With upkeep `c` per component from income `g`, a cap `m` on arrivals, and interaction,
   it is viable when the components tolerate the inputs from up to `m` of them and `m c ≤ g`
   (`paid_viable`), and nothing is viable when `g < m c` (`paid_doomed`); in a crowding instance the
   newcomers break components that were viable alone (`crowd_viable`, `crowd_doomed`).
   `IntegratedGrow.lean` joins these in one agent and one theorem (`unified`). The components are in the
   agent's state: they arrive on any stream fixed in advance, interact, cost `c` each, are declined beyond a
   cap `m`, and carry a hidden type that the rule may use only after their first step. The agent senses once
   every `q i + 1` steps at cost `σ`, pays capacity upkeep, and switches capacity at the detector's alarm.
   Over infinitely many changes, if the per-change terms have partial sums at most `ε`, the probability of any
   modelled failure (false alarm, miss, unmet demand beyond `X`, negative reserve, a component outside its
   constraint) at sensing times within the first `N` changes is at most `ε`, for every `N` (`unified`,
   `grow_forever`; `within_block` covers the steps between sensing times). Such windows exist for every
   `ε > 0` and `β < 1` (`unified_exists`, via `Forever.windows_exist`); with one fixed window the sum of terms
   grows at least linearly (`Forever.fixed_window_sum`). The windows must grow, so the conditions
   `(Wf i + 1)(q i + 1)|v_{i+1} − v_i| ≤ X` and `Tf i · a_i + k · b_i ≥ 0` require demand jumps to shrink, or quiet
   periods to lengthen when blind operation loses money. Each budget condition is needed in the model:
   a block that loses money with `m` components fails when newcomers keep coming (`deficit_fails`: cap too
   high, or sensing too often), and sensing too rarely fails after a rise (`sparse_fails`). An instance with
   crowding components, cap 3 and sensing every second step meets every condition for every arrival stream in
   `[0, 1]` (`inst_forever`).
   `TwoStageSense.lean` extends the sensing-and-switching results to randomized adaptive policies and
   observation-driven sensing frequency. Any randomized policy that adaptively chooses both whether to sense
   (up to `k` post-change observations) and whether to switch has total failure across the unchanged and changed
   worlds at least `ρ^(2k)/2` (`rand_sense_lower`, `two_world_rand_lower`, `two_world_rand_max`), even after an
   arbitrary quiet period with unlimited sensing. Observation-adaptive two-stage sensing patrols slowly (every
   `q + 1` steps) and escalates to every-step burst verification on an alert observation, aborting back to patrol
   immediately on a quiet observation; a two-mode exponential supermartingale gives an anytime reserve-solvency
   bound `α^((r₀ − B)/u)` independent of the quiet horizon `T` (`solvency_anytime`, `patrol_bound`,
   `two_stage_world1`, `two_stage_physical`). On one concrete system, every fixed sensing period either goes
   bankrupt deterministically (`q + 1 < 10`) or caps post-change observations at `2` and forces worst-case
   failure `≥ 1/64` for every randomized policy (`10 ≤ q + 1`), while the two-stage adaptive policy achieves
   worst-case failure `≤ 1/256 < 1/64` (`adaptive_beats_all_fixed`).
   `OpenWorldUnified.lean` closes four remaining structural limits of `IntegratedGrow`: (i) a mixture
   Shiryaev–Roberts detector handles unknown post-change laws drawn from a finite family (`mix_fa_anytime`
   `≤ 1/A`, `mix_bad_anytime` with `A / π(θ₀)`, `mix_agent_forever`, `mix_windows_exist`); (ii) newcomer hidden
   types are inferred over multiple steps by eliminating types inconsistent with observed outputs rather than
   revealed after one step (`belief_sound`, `belief_ok`, `polB_blind`), and on a 3-type binary-observation family
   a 2-step belief policy stabilises all three while no 1-step binary rule can (`multistep_beats_onestep`);
   (iii) arrivals come from an arbitrary state- and time-reacting adversary (`adv : OSt → Option _`); and
   (iv) components can be retired when regime caps tighten (`retire_necessary`). All four combine in one
   indefinite-viability theorem (`unified_open_world`) with a non-vacuous boom/bust instance oscillating across
   the 3-component affordability threshold (`inst_open_world`, `inst_open_world_satisfiable`,
   `inst_no_retire_fails`).
   `AdaptiveForever.lean` combines observation-adaptive two-stage sensing with indefinitely many changes and
   unaligned change times using a logarithmic burst schedule (`anytime_burst_exists`, `anytime_two_stage`,
   `unaligned_physical`, `adap_forever`, `adap_forever_exists`). `CompositeNoisy.lean` replaces the Bhattacharyya
   exponent (`s = 1/2`) with any Chernoff exponent `s ∈ (0, 1)` (strictly tighter, `chernoff_strictly_better_than_bc`),
   replaces known pre-change laws with uncountable dominating envelopes `μ ≤ q` (`env_uncountable_family`,
   `env_agent_forever`), and adds noisy stochastic hidden-type inference (`noisy_ident_error`,
   `joint_env_and_noisy_types`). `ChernoffLower.lean` proves the matching Chernoff–Stein lower bound for both
   batch tests and arbitrary randomized sequential stopping rules (`chernoff_lower_batch`, `chernoff_lower_seq`,
   `chernoff_exponent_tight`). `GrandUnified.lean` adds multi-attempt patrol confirmation with Stage-2
   Envelope-Mixture-SR (`multiPost_bound`, `srAttempt_bound`, `grand_unified_open_world`) and endogenous
   optimal cap and sensing-period design (`optimal_cap_formula`, `optimal_period`, `optimal_design`).
   Earlier indefinite-change modules (`Forever`, `IntegratedGrow`, `OpenWorldUnified`, `AdaptiveForever`,
   `CompositeNoisy`, `GrandUnified`) bounded failure over every finite prefix of `N` changes.
   `InfiniteSurvival.lean` closes the infinite-horizon gap. It builds the Ionescu–Tulcea probability measure
   `trajLaw` on infinite observation streams `ℕ → Ω` and proves that finite-horizon recursions agree with
   it (`trajLaw_prefix_integral`, `infinite_survival_of_prefix_bound`). Its main theorem
   (`exists_policy_forall_env_infinite_survival`) fixes one policy `π = (As, Wf)` before the run starts.
   Across every environment `E` in the envelope class—with history-dependent pre-change laws `E.μ i ≤ qs i`,
   epoch-indexed post-change regimes `E.θ₀ i`, and a state-reacting arrival adversary `E.adv`—the event
   `SurviveForever π` has probability at least `1 − ε`, and every surviving trajectory keeps the physical
   agent viable forever.

   `InfiniteSurvivalSharp.lean` sharpens that theorem and maps its failure boundaries.
   First, it replaces the epoch-indexed sequence `E.θ₀ i` with a full history-reactive adversary
   `E.advPost i h_chg` that reads the entire trajectory up to the change instant before choosing `θ₀ ∈ Θ`
   (`exists_policy_forall_fully_reactive_env_infinite_survival`).
   Second, it builds a concrete numerical model with no abstract assumptions left beyond `ε ∈ (0, 1]`
   (`concrete_infinite_survival_instance`: binary observations, envelope `9/16`, separation `15/16`, and the
   boom/bust agent with 2-step belief inference and cap shrinking `3 → 1`).
   Third, it proves where survival breaks: zero or vanishing separation (`zero_separation_floor`,
   `vanishing_separation_window_lower`, `vanishing_separation_blowup`), vanishing prior floors on countable
   `Θ = ℕ` (`countable_prior_floor_vanishes`, `countable_prior_window_unbounded`), and shortfalls in reserve
   or jump tolerance (`reserve_deficit_breaks_viability`, `jump_exceeds_tolerance_breaks_viability`).
   Fourth, it treats countable observation alphabets `ℕ`: any finite binning `φ : ℕ → Fin K` preserves
   domination and lifts infinite survival whenever binned separation stays below `1`
   (`binned_infinite_survival`), while every fixed finite binning collapses some distinct positive pair
   `μ ≠ ν` on `ℕ` into identical binned laws (`finite_binning_blind_pair`).
   Six further modules close mathematical open questions across the library: `UpkeepConvexFormula.lean` proves
   exact greedy optimality for arbitrary convex non-decreasing upkeep at `η = 0` (`convex_iff`, `convex_cheap_iff`)
   with sharp counterexamples for concave upkeep (`concave_greedy_fails`) and convex upkeep with decay
   (`convex_decay_greedy_fails`); `AdaptiveIdentify.lean` covers optional-stopping Bayesian identification and
   uncountable `[0,1]` world classes (`bayes_opt_stop_error`, `uncountable_exact_impossible`,
   `uncountable_eps_net_ident`); `BrakeDelayDiverge.lean` proves explicit divergence for every `d ≥ 1` and
   `k > kEdge d` from `(0,…,0,1)`, every standard basis start, and every nonzero constant start
   (`imp_unbounded`, `basis_unbounded`, `const_unbounded`, `exists_decaying_nonzero`); `McMillan.lean` proves
   the Karush–McMillan inequality for uniquely decodable codes; `NoisyCapacityGeneral.lean` extends `NoisyCapacity`
   to arbitrary priors (`weak_converse_general`) and proves random-coding achievability on `BSC(ε)`
   (`bsc_achievable`, `cutoff_lt_one`); `StochasticLimits.lean` proves the exact `TwoSpeed` EMA stationary
   variance `η σ² / (2 − η)` and the `GrowthValue` weak LLN via Chebyshev; `WaldUnbounded.lean` proves general
   measure-theoretic unbounded Wald's identity (`wald_unbounded_general`) and unbounded-horizon sequential
   Watcher limits (`delay_bound_unbounded`, `false_alarm_unbounded`, `no_stop_prob_tendsto_zero`);
   `InternalModelFeedback.lean` proves closed-loop Francis–Wonham necessity (`closed_loop_internal_model`,
   `closed_loop_output_disturbance`) and constructive deadbeat/robust tracking (`feedback_deadbeat_tracking`,
   `feedback_robust_tracking`); and `ClassicalKernelBridges.lean` proves the 2×2 and 3×3 Routh–Hurwitz criteria
   (`routh_hurwitz_2`, `routh_hurwitz_3`) and bridges Kuramoto, Turing, Liouville, FreeEnergy, FastSlow,
   EntropyProduction and Autocatalytic RAF directly to `OWRV.RecursiveViability.Kern`.
2. Viability is not predictable in general: for computable deterministic systems "never fails" is undecidable and
   not even semi-decidable; it is decidable over a finite horizon or a finite state space
   (`ViabilityUndecidable.lean`). Every prediction here lives in such a fragment.
3. Worst-case and practical necessity come apart: in 600 held-out random environments, 53.7% of worst-case-necessary
   (configuration, capacity) pairs are not necessary on average, and 627 pairs go the other way
   (`analysis/coupled_stochastic`, pre-registered).
4. In the model, the Brake helps under delayed feedback with gain ≥ 1 and hurts without delay; the boundary is near
   gain 1 (simulation only; as mapped, this fails in banks, firms and bacteria).
5. Reproducible: code, frozen pre-registrations, data hashes and a clean-clone rerun (including the 26 h
   stochastic run) reproduce byte for byte.

**Narrow empirical claims (real systems, mapped capacities):**
6. Regulation is needed when a cell must switch carbon or nitrogen source (revised prediction, passed in 15
   held-out bacteria; small, close to known physiology, did not transfer to yeast).
7. Partial loss of an essential function costs less growth where demand is lower (*E. coli* CRISPRi; modest,
   close to growth laws).
8. Envelope (Skin) knockouts die later than other essential knockouts, as the model orders them (*A. baylyi*).

**Negative results:**
9. Fixed upkeep cost of capacities is not observed: six pre-registered cost tests in bacteria and yeast fail; the
   data fit cells that switch unneeded capacities off.
10. The Brake and stress-Watcher predictions, as mapped, are refuted in banks, firms and bacteria.
11. The predicted failure order of the two capacities that could be mapped (Watcher before Skin) is reversed.

**Cannot be claimed:** that the theory predicts in general which capacities real systems need or at what cost;
that "Lean-verified" says anything about a real system; that Brake loss kills fastest in a real system (never
tested: no real counterpart was found); that the intervention predictions are calibrated (none are); any universal
"five organs" law (`OpenWorld.lean` proves there is none).

In one sentence: a formally verified, reproducible viability model that proves general limits on prediction and
separates worst-case from practical necessity; its real-world content is narrow (context-dependent need), and its
fixed-cost assumption is falsified by real data.

## Open questions (2026-12-06)

Not proved, or not tested, anywhere in this repository:

1. **Capacity kernel at positive income slack (C1) with decay and convex upkeep (mostly closed).** `SlackKernel.lean` (`η = 0`)
   and `SlackDecay.lean` (`0 ≤ η ≤ 1`, drift `d = v − η X ≥ 0`) prove the kernel equals the kernel for a finite
   number of steps, `⌈p (d − ρ)/s⌉ + 1`, so computing it means solving a finite linear programme; with capacity
   at least `d` every state of `K` is viable; and when the reserve nearly covers the missing capacity there is a
   closed form. Without decay the whole kernel has a closed formula (`SlackFormula.lean`): the greedy plan
   (answer fully, spend the whole reserve on capacity) is optimal, so a state is viable iff its greedy climb
   `e + m⁺ + Σ_k M_k⁺` stays within `X` (for `κ ≤ p`; for `κ ≥ p` iff `e + (v − ρ) ≤ X`). The case `d < 0` is
   closed (`DriftSigns.lean`): negative income empties the kernel, `|v| ≤ η X` needs no capacity, and
   `v < −η X` reduces to `SlackDecay` by reflecting the error. **Closed 2026-12-04 with decay**
   (`DecayValue.lean`, `decay_exact`): for `0 < η < 1`, `κ < p`, `d ≥ 0`, the kernel is `|e| ≤ X` plus one
   weighted sum `Σ_{k<n} (1−η)^{−(k+1)} z_k ≤ X − e` along an explicit plan `z` (greedy if greedy closes within
   `M + 1` steps, where `M` is the sign change of `φ(m) = 1 − rλ Σ_{t<m} ((1−r)λ)^t`; otherwise capped steps then
   a deadline plan or an overshooting greedy tail). Optimality is proved by complementary slackness with explicit
   dual weights. `κ ≥ p` is `cheap_iff`. `DecayGreedy.lean` shows greedy alone is not optimal (an explicit
   viable state that greedy loses at step 7). This is an exact characterisation, not a single-line closed formula:
   the plan's length and switch point depend on the state.
   `SlackHover.lean` proves that more income never shrinks
   the kernel, that holding the error at any affordable level is viable, and that slack strictly enlarges it. With upkeep that grows with
   capacity, `UpkeepKernel.lean` gives the exact kernel for free buying or capacity at or above the drift and a
   bracket of width at most p(d − ρ) otherwise; `UpkeepFormula.lean` closes affine upkeep without decay.
   **Closed 2026-12-06 for arbitrary convex non-decreasing upkeep at `η = 0`** (`UpkeepConvexFormula.lean`,
   `convex_iff`, `convex_cheap_iff`): greedy optimality holds for every convex non-decreasing upkeep `c` without
   decay, and both boundaries are sharp—greedy fails for concave upkeep at `η = 0` (`concave_greedy_fails`) and
   for convex upkeep `c(r) = r²` with positive decay `η > 0` (`convex_decay_greedy_fails`). Only an exact
   characterisation of nonlinear convex upkeep with positive decay `η > 0` remains open (bracketed in
   `UpkeepKernel.lean`).
2. **"Exactly five."** No theorem says these five demands are the right or complete list. `OpenWorld.lean`
   shows completeness holds only relative to a world class and fails for an open one.
3. **Real systems.** The exact, deterministic cross-scale map φ is proved (`CrossScale.lean`), but no real
   system has been shown to instantiate these models; the lumpability test has not been run on a real
   logged agent. Most real-system predictions tested so far failed (see "Tests on real systems").
4. **Open-ended novelty.** Unknown world classes are covered. Component growth is formalised in restricted
   models (`GrowState`), composed with periodic sensing, reserve and indefinitely many changes in `IntegratedGrow`,
   and extended in `OpenWorldUnified`, `AdaptiveForever`, `CompositeNoisy`, `GrandUnified`, and `InfiniteSurvival`:
   the arrival adversary reacts arbitrarily to the agent's current state and clock; components can be retired when
   regime caps shrink (`retire_necessary`); hidden newcomer types are inferred over multiple steps with either
   deterministic belief elimination (`OpenWorldUnified`) or noisy stochastic observations (`CompositeNoisy`);
   pre-change laws may be any history-dependent law inside an uncountable dominating envelope `μ ≤ q` and
   post-change laws are drawn from a finite family using general Chernoff exponents `s ∈ (0, 1)`; observation-adaptive
   two-stage sensing with multi-attempt patrol confirmation and anytime logarithmic burst schedules works across
   indefinitely many unaligned changes (`AdaptiveForever`, `GrandUnified`); component caps and sensing periods are
   endogenously optimised (`optimal_cap_formula`, `optimal_period`, `optimal_design`); and `InfiniteSurvival` /
   `InfiniteSurvivalSharp` lift finite-prefix risk bounds to a genuine Ionescu–Tulcea probability measure on
   `ℕ → Ω`, achieving `∃ π, ∀ E ∈ ℰ, P_{π,E}(SurviveForever) ≥ 1 − ε` even against a history-reactive post-change
   adversary (`exists_policy_forall_fully_reactive_env_infinite_survival`), with a concrete non-vacuous numerical
   instance (`concrete_infinite_survival_instance`) and sharp boundaries for vanishing separation, countable
   `Θ = ℕ` priors, resource deficits, and countable `ℕ` observation alphabets.
   What remains open: indefinitely many changes with growing windows still require demand jumps to shrink or quiet
   periods to lengthen (with a fixed window and `β > 0` each per-change term is bounded below by a positive
   constant, `Forever.bound_floor`); uniform windows still require finite post-change candidate sets with a
   positive prior floor (`countable_prior_window_unbounded`); fixed finite binning on `ℕ` has blind fibers
   (`finite_binning_blind_pair`); and general open-ended novelty (unbounded new component kinds, unidentifiable
   types, or real-world instantiation) is not solved.
5. **Identification (closed 2026-12-06 on the stated model targets).** `AdaptiveIdentify.lean` proves
   optional-stopping Bayesian identification (`bayes_opt_stop_error`, `opt_stop_timeout_bound`), impossibility of
   exact finite-time identification on uncountable `[0, 1]` (`uncountable_exact_impossible`), and finite-sample
   `ε`-net identification (`eps_net_cover`, `uncountable_eps_net_ident`). General nonparametric / infinite-dimensional
   world classes remain open.
6. **Delayed Brake (closed 2026-12-06).** The exact window is proved for every delay (`BrakeDelayExact.lean`,
   `BrakeDelayAtEdge.lean`); `BrakeDelayDiverge.lean` now proves explicit divergence for every `d ≥ 1` and
   `k > kEdge d` from the impulse start `(0,…,0,1)` (`imp_unbounded`), every standard basis start `e_j`
   (`basis_unbounded`), and every nonzero constant start `(c,…,c)` (`const_unbounded`), while
   `exists_decaying_nonzero` explains why `d ≥ 2` admits decaying nonzero trajectories unlike `d = 1`.
7. **Classical results proved only in special cases (several closed 2026-12-06):**
   * fast–slow: scalar linear fast variable (`FastSlowFlow.lean`) and discrete time (`SlowTracking.lean`),
     bridged to `Kern` in `ClassicalKernelBridges.fast_slow_kern_eq`; general Tikhonov–Fenichel remains open;
   * Liouville: linear flows and maps (`Liouville.lean`, bridged to `Kern` in `ClassicalKernelBridges.liouville_kern_volume`/`null`);
     `d/dt log vol = div f` for general nonlinear flows remains open;
   * internal model: **closed in feedback form 2026-12-06** (`InternalModelFeedback.lean`: closed-loop Francis–Wonham
     necessity `closed_loop_internal_model`, `closed_loop_output_disturbance`, constructive deadbeat tracking
     `feedback_deadbeat_tracking`, and structural stability `feedback_robust_tracking`); multivariable MIMO
     extensions remain open;
   * noisy probing: **extended 2026-12-06** (`NoisyCapacityGeneral.lean`: general non-uniform prior weak converse
     `weak_converse_general` and BSC random-coding achievability `bsc_achievable` with Gallager cutoff factor
     `cutoff_lt_one`; exact strong converse / capacity-achieving typicality remains open);
   * data rate: scalar, linear, noise-free, uniform; pointwise and stochastic versions remain open;
   * Kuramoto: two oscillators (bridged to `Kern` in `ClassicalKernelBridges.kuramoto_kern_iff`) and existence of a
     locked state for `N`; stability for `N > 2` and the mean-field threshold `K_c = 2/(π g(0))` remain open;
   * phyllotaxis: golden-ratio approximation and Hurwitz's theorem; packing optimality of the golden angle remains open;
   * coding: **closed 2026-12-06** (`McMillan.lean` proves Karush–McMillan `mcmillan_inequality`, `mcmillan_binary`,
     and `ud_expected_length_ge` for arbitrary uniquely decodable codes);
   * Wald's identity: **closed 2026-12-06** (`WaldUnbounded.lean` proves general measure-theoretic unbounded Wald's
     identity `wald_unbounded_general` and unbounded-horizon sequential Watcher limits `steps_tendsto_inf`,
     `gain_tendsto_inf`, `delay_bound_unbounded`, `false_alarm_unbounded`, `no_stop_prob_tendsto_zero`);
   * Routh–Hurwitz, `TwoSpeed` stationary variance, and `GrowthValue` LLN: **closed 2026-12-06**
     (`ClassicalKernelBridges.routh_hurwitz_2`/`routh_hurwitz_3`, `StochasticLimits.emaVar_formula`/`emaVar_tendsto`,
     `StochasticLimits.growth_lln_chebyshev`/`growth_lln_tendsto`); continuous barrier pricing (Itô, Black–Scholes)
     remains open.
8. **Detection and survival.** `DetectSurvive`, `ExpTail`, `ChangePoint`, `MultiChange`, `AgentChain`,
   `DetectNecessary`, `ValueOfInfo`, `AnytimeDetect`, `AnytimeChain`, `GrowState`, `Integrated`, `AdaptiveSense`,
   `Domains`, `Forever`, `IntegratedGrow`, `TwoStageSense`, and `OpenWorldUnified` built up finite-prefix risk
   bounds for joint detection and viability. Four new modules close the remaining theoretical gaps noted earlier:
   * `AdaptiveForever.lean` removes the linear-in-`T` false-alarm term and one-change restriction of two-stage
     sensing (logarithmic burst schedule, unaligned change times, indefinite multi-change bound `adap_forever`);
   * `CompositeNoisy.lean` replaces known pre-change laws with uncountable dominating envelopes `μ ≤ q`, replaces
     the fixed Bhattacharyya exponent `s = 1/2` with general Chernoff exponents `s ∈ (0, 1)`
     (`chernoff_strictly_better_than_bc`), and adds noisy stochastic hidden-type inference (`noisy_ident_error`,
     `joint_env_and_noisy_types`);
   * `ChernoffLower.lean` proves the matching Chernoff–Stein converse for both batch tests and arbitrary randomized
     sequential stopping rules (`chernoff_lower_batch`, `chernoff_lower_seq`, `chernoff_exponent_tight`), showing
     the optimal Chernoff exponent is tight;
   * `GrandUnified.lean` adds multi-attempt patrol confirmation + Stage-2 Envelope-Mixture-SR
     (`grand_unified_open_world`) and endogenous optimal cap and sensing-period selection (`optimal_design`);
   * `InfiniteSurvival.lean` and `InfiniteSurvivalSharp.lean` remove the finite-prefix-only probability limit
     by constructing the Ionescu–Tulcea infinite-trajectory probability measure `trajLaw` on `ℕ → Ω`, proving
     `∃ π, ∀ E ∈ ℰ, P_{π,E}(SurviveForever) ≥ 1 − ε` against history-reactive pre-change laws, history-reactive
     post-change adversaries (`exists_policy_forall_fully_reactive_env_infinite_survival`), and state-reacting
     arrival adversaries, verifying non-vacuity on concrete numbers (`concrete_infinite_survival_instance`), and
     mapping exact failure boundaries for `β → 1⁻`, countable `Θ = ℕ` priors, reserve/jump deficits, and
     countable `ℕ` alphabets (`binned_infinite_survival`, `finite_binning_blind_pair`).
   Still open in detection and survival: exact viability kernels for general nonlinear multi-component interaction,
   continuous-state / nonparametric infinite-alphabet observation laws without fixed finite binning, and empirical
   validation on real systems.

## Classification of results (2026-12-08)

The statement count (3528) measures formalisation, not discovery: it includes supporting lemmas,
intermediate steps and textbook mathematics. Every module falls into one of four kinds. The assignment
is the author's judgement and has not been checked against the literature exhaustively; "known" below
means the mathematics is published, and the contribution is only the Lean proof.

| Kind | What it establishes | Modules |
|---|---|---|
| **1. Known mathematics, formalised** | Published results, proved in Lean | `Statistics/*` (Hoeffding, Bennett, Chernoff–KL, Poisson bounds, Ville); `Upstream/*` (379 modules ported from `PaperLib` and `TauCeti` under Apache-2.0; see `THIRD_PARTY_NOTICES.md`); `Classical/` Consensus, Homeostasis, Variety, ErrorThreshold, PriceFisher, TuringInstability, BarrierPricing (discrete), KuramotoTwo, KuramotoN, KuramotoLock, GoldenApprox, GoldenSharp, Hurwitz, Phyllotaxis, PowerLaw, EntropyProduction, Autocatalytic; `Dynamics/` LinearStability, VolumeContraction, JacobianContraction, Liouville, Bifurcation1D, HopfLinear, GrowthRate, SlowFast, SlowTracking, FastSlowFlow, InternalModel, ShiftAnnihilator, ControllerModel, InternalModelFeedback; `Information/` FiniteEntropy, MaxEntropy, CompressionCode, NoisyCapacity, NoisyCapacityGeneral, StochasticLimits, FreeEnergy, GoodRegulator, ControlEntropy, DataRate; `Resources/` MurrayLaw, MurrayGeneral, DivisionArea; `World/` IdentifyShannon, McMillan; `Architectures/FiveOrgan/` BrakeDelay* (including BrakeDelayDiverge), GoldenEdge, WaldUnbounded (general Wald identity) |
| **2. Known tools, new statements** | Standard techniques applied to the project's own questions | `Core/ViabilityUndecidable` (halting reduction); `Classical/` SystemsMath, EscapeKernel, SurvivalSelection, ClassicalKernelBridges (Routh–Hurwitz + classical results bridged to viability kernels); `Information/` SensingRate, KnownStart, Scrambling, NoisyProbe, NoisyProbeBound, GrowthValue, Witness; `CrossScale/` DiffContrast, BlockConcentration, MarkovOrder, MarkovOrderK, FadingMemory; `Statistics/VilleTwoArm`; `Architectures/FiveOrgan/` WatcherKL, WatcherTest, WatcherSequential, WaldUnbounded (unbounded Watcher limits) |
| **3. OWRV results** | Statements specific to open-world recursive viability | `Core/*` (except ViabilityUndecidable); `World/*` (except IdentifyShannon, McMillan): probabilistic sandwich, hazard mixtures, value and cost of identification, countable worlds; `Resources/*` (except Murray, DivisionArea): capacity cost, edge kernels, ClimbKernel, OverAdaptation, SlackHover, SlackKernel, SlackDecay, SlackFormula, DriftSigns, DecayGreedy, DecayValue, UpkeepConvex, UpkeepKernel, UpkeepFormula, UpkeepConvexFormula, shared reserves, DetectSurvive, ExpTail, ChangePoint, MultiChange, AgentChain, DetectNecessary, AnytimeDetect, ValueOfInfo, GrowState, AnytimeChain, Integrated, AdaptiveSense, Domains, Forever, IntegratedGrow, TwoStageSense, OpenWorldUnified, AdaptiveForever, CompositeNoisy, ChernoffLower, AdaptiveIdentify, GrandUnified, InfiniteSurvival, InfiniteSurvivalSharp; `CrossScale/` CrossScale, CrossScaleApprox, CrossScaleContract, CrossScaleHazard, CrossScaleLongRun, CrossScaleMarkov, CrossScaleTest, CrossScaleContrast; `Dynamics/` CoupledEndogenous, ModelRevision, MultiAgentEvolution, EvolutionaryTrap, AdaptiveCompression; `Information/` Compression, CompressionInfo, UsefulCompression; `Architectures/FiveOrgan/*` not listed above (the five-capacity agent as one architecture, including OpenWorld, OrganCount, JointViability, MaxSpend, Stacking, Nesting) |
| **4. Empirical findings** | Pre-registered tests, not Lean | `analysis/` (see "Tests on real systems": most non-trivial real-system predictions failed) |

**How the known mathematics connects to OWRV.** Only some kind-1 modules are used by an OWRV module. By
import: the Statistics modules feed the CrossScale tests; `MaxEntropy` feeds `IdentifyAverage`;
`SystemsMath` restates Consensus, Homeostasis, Variety, ErrorThreshold and PriceFisher as kernel facts; and
`ClassicalKernelBridges.lean` directly links `KuramotoTwo`, `TuringInstability`, `Liouville`, `FreeEnergy`,
`FastSlowFlow`, `EntropyProduction` and `Autocatalytic` to `OWRV.RecursiveViability.Kern`. Other kind-1
additions (`GoldenApprox`, `GoldenSharp`, `Hurwitz`, `Phyllotaxis`, `PowerLaw`, `DivisionArea`, `Bifurcation1D`,
`HopfLinear`, `BarrierPricing`) remain formalised background not yet linked to a viability kernel.

## Layout

Until 2026-11-30 the repository was called `cybernetics`, the library `FiveOrgans` and the namespace `FiveOrgans`.
Theorem names are unchanged except for the prefix: `FiveOrgans.X.thm` is now `OWRV.X.thm`. Files are grouped by
topic:

```
OpenWorldRecursiveViability/
  Core/          viability kernels, stochastic viability, recursive viability, the OWRV sandwich, kernel bridges
  World/         unknown worlds under a prior: probabilistic sandwich, hazard mixtures, value and cost of identification
  Resources/     capacity cost, the edge kernel with buyable capacity, resource ecology, allocation
  Dynamics/      agent and environment that change together, internal model, model revision, multi-agent evolution, traps,
                 linear stability, volume contraction, Liouville, bifurcations, fast–slow tracking
  Classical/     Price–Fisher, consensus, homeostasis, requisite variety, error threshold, escape kernel, barrier pricing,
                 Kuramoto, power laws, phyllotaxis and Hurwitz, entropy production, autocatalytic sets
  CrossScale/    the cross-scale map φ, lumpability, Markov order, fading memory
  Statistics/    concentration inequalities and anytime-valid tests used by the φ tests
  Information/   predictive compression, sensing rate, data rate, control and entropy, noisy probes, good regulator, witnesses
  Architectures/FiveOrgan/   the five-organ hypothesis: Memory, Watcher, Brake, Skin, Spotlight, TwoSpeed and their combinations
  Audit.lean     `#print axioms` for every audited statement
```

The memory-adequacy notion lives in `Core/Memory.lean` and `Core/MemoryViability.lean` (moved from
`Architectures/FiveOrgan/` on 2026-12-02; same names, so the audit lines are unchanged; the old paths are kept as
one-line re-exports). The `Information/` modules import only `Core/`, `World/` and each other.

`FiveOrgans/CoupledEndogenous.lean` is kept byte-for-byte as a frozen snapshot, because the pre-registration in
`analysis/coevolution/` hashes it at that path. It is not part of the build. The library copy is
`OpenWorldRecursiveViability/Dynamics/CoupledEndogenous.lean`, identical apart from the namespace prefix. Comments in
the frozen analysis scripts still use the old names.

## Modules

```
Memory.lean       what a safe agent must remember; exact adequacy; ≥ log₂ k bits bound
Watcher.lean      checker helps iff (1−p)β − pα > c; sham hurts; forced checking → β/(α+β)
Brake.lean        bounded iff g−1 ≤ b ≤ g+1 (too little and too much brake both diverge)
Viability.lean    invariance; myopically-best action destroys viability and loses long-run
BrakeDelay.lean   one-step-delayed brake: k ∈ (1,2] stable without delay, unstable with it
WatcherFallback.lean  flag → defer to fallback; flag-everything gives accuracy r regardless of p
Spotlight.lean    capacity-limited attention: right spotlight optimal, wrong one worse than none
Skin.lean         robust invariance under disturbance; feed-and-protect window ρmin·D ≤ (1−μ)K
WatcherCompliance.lean gain = q·G: a Watcher is only as good as the agent's willingness to act on it
BrakeDelay2.lean  two-step delay: stable below (√5−1)/2 ≈ 0.618, blows up above (one-step fine up to 1)
BrakeDelayD.lean  any delay d: bounded for small gain k ≤ d^d/(d+1)^(d+1) (range shrinks ~1/(e(d+1)))
BrakeDelayUnstable.lean  any delay d ≥ 1: gain k > 1 diverges (Vieta over ℂ); undelayed is safe up to 2; one-step window exact (k ≤ 1)
WatcherSpillover.lean  Watcher gain with compliance q and spillover s; adversarial ledger costs q·p
BrakeDelayEdge.lean  edge gain k_d = 2 sin(π/(2(2d+1))) is marginal for every d, decreasing in d
BrakeDelayExact.lean exact window for every d ≥ 1: all trajectories bounded for k < k_d (roots inside unit circle + Gelfand), some unbounded for k > k_d
BrakeDelayAtEdge.lean at k = k_d every trajectory is bounded (unit roots e^{±iθ_d} simple, the rest inside); closed window 0 < k ≤ k_d ⇔ bounded
JointCorrelated.lean joint viability without independence: Fréchet bounds; sufficiency, necessity, one-out-kills hold under any coupling
ViabilityStochastic.lean  hazard budgets: summable hazard viable, constant hazard dies
Claims.lean       the licensed claims on concrete instances: absence fails; misconfigured worse than absent
BrakeViability.lean  Brake × Viability: in-window brake makes a deviation-driven hazard summable; out of window survival → 0
WatcherViability.lean  Watcher × Viability: a static Watcher delays death but cannot prevent it; a learning Watcher is viable
SkinViability.lean  Skin × Viability: in window, never breached (survival 1); out of window, a steady admissible push kills
TwoSpeedViability.lean  Two-speed × Viability: one rate for both demands dies; fast+slow pair survives
MemoryViability.lean  Memory × Viability: memoryless can be worn down by look-alike histories; a safe memory survives every environment
SpotlightViability.lean  Spotlight × Viability: correct focus is survival-optimal; spread-thin and misdirected each die in some world
JointViability.lean  joint theorem: with independent organ hazards, viability needs every organ in budget (weakest link); budgets add
CrossScale.lean         φ: micro→macro; implementing (commutes with dynamics AND interventions) transfers every ablation verdict; behaviour-only matching is trivial (any non-repeating orbit reproduces any sequence) and does not license ablation claims
CrossScaleApprox.lean   approximate φ (mismatch η, macro L-Lipschitz, L<1): drift ≤ η/(1−L); verdicts with margin ≥ η/(1−L) transfer (incl. ablation), edge verdicts can flip for any η>0
CrossScaleHazard.lean   stochastic φ at hazard level: |surv a − surv b| ≤ Σ|a_i − b_i|; lifetime verdicts transfer iff mismatch summable (constant mismatch flips them)
CrossScaleMarkov.lean   state-level stochastic φ: lumpable chain ⇒ micro survival = macro survival (exact); approx. lumpable (error η) ⇒ gap ≤ nη; state-dependent hazards in [q,h] ⇒ survival in [(1−h)^n,(1−q)^n]
CrossScaleTest.lean     data-side φ test: estimated defect η (computed from logs) + row error δ (sampling bound) ⇒ true survival gap ≤ n(η+δ); within-block gap > 2δ refutes lumpability onto every Q. Runner: analysis/lumpability_test.py
CrossScaleContract.lean horizon-free φ bound: if the macro chain leaves the alive set w.p. ≥ q per step, gap ≤ η/q (data form (η+δ)/q) at EVERY n; sharp: with no exit the gap → 1 (no_uniform_without_exit)
OrganCount.lean         why five: lasting viability forces every demand to be served; single-purpose organs ⇒ #organs ≥ #demands (five_demands_need_five); k-purpose ⇒ d ≤ k·m; one generalist organ suffices (generalist_survives)
RequisiteThresholds.lean each capacity has its own trigger: k is necessary iff feature f_k passes θ_k (necessary_iff, viable_iff); every demand profile is realisable, so no single scalar complexity score with cut-offs reproduces them (no_single_cutoff); bridges: delay for the Brake (brake_threshold, coupled_threshold), instability and observation error for sensing/Watcher (sensing_demanded_iff, observation_demanded_iff; scaling the system alone changes nothing, sensing_scale_free), disturbance size for the Skin (skin_threshold), catch-up precision for two speeds (single_rate_iff), aliasing for Memory (memory_demanded_iff). Model statements; that real systems add organs at these thresholds is EMP?
BrakeWatcherLatency.lean Watcher gating the Brake adds delay: stable edge kEdge strictly falls with delay (kEdge_strictAnti) and → 0; some gains stable without review are unstable with it (latency_destabilizes); every fixed gain breaks under enough latency (latency_breaks_any_gain)
RowConcentration.lean   the runner's δ, proved: ℓ¹ concentration P(‖p̂−p‖₁ ≥ ε) ≤ 2^m·exp(−Nε²/2) from Mathlib's Hoeffding (l1_tail), union over rows (rows_tail), δ formula solves it (delta_solves). Assumed: each state's successors are N i.i.d. draws
CrossScaleContrast.lean one pre-registered contrast: two-sided Hoeffding for one set (set_tail), radius formula (t_solves), a gap beyond t₁+t₂ refutes exact lumpability (contrast_refutes). Smaller δ than the full test, but it tests one contrast only
DiffContrast.lean       sharper contrast: weighted Hoeffding on the difference p̂₁ − p̂₂ (diff_tail, radius diff_t_solves, refutation diff_refutes). Used for the pre-registered ETH/XRP test (analysis/CONFIRM_DIFF_RESULT_2026-11-22.md)
MarkovOrder.lean        Markov order as lumpability: a 2nd-order chain lifts to pairs; 'previous state irrelevant' iff the lift is lumpable via Prod.snd (markov_iff_lumpable), survival transfer (sv_markov), the Markov check is a lumpability test (markov_check_refutes), memory witness (mem_not_markov)
MarkovOrderK.lean       every order: abstract history chains (liftH), order reduction ⇔ lumpability through the forgetting map (order_iff_lumpable), survival transfer (sv_order), order check = lumpability test (order_check_refutes); windows Fin (m+1) → X with shift = snoc ∘ tail (window_order_iff, window_sv)
RandomCount.lean        random visit counts: union bound over every count 1..T (random_index_le), difference test with random counts (random_diff), calibrated radius log(2T²/α) (random_diff_alpha)
FadingMemory.lean       memory that fades: long vs short history survival gap ≤ n·η (fading_sv), enough that same-short-part histories differ ≤ β (memory_var_bound), windows (window_fading_sv), geometric fading ⇒ some finite order works (geometric_order)
BlockConcentration.lean block-level φ test: concentration costs 2^|Y| (blocks), not 2^m (micro states); random visit counts via union over 1..T (blk_rows_alpha)
PoissonTail.lean        Chernoff/Poisson tail for [0,1] variables: P(p̂ ≥ a) ≤ exp(−N·(a log(a/p) − a + p)); far tighter than Hoeffding for rare outcomes
PoissonConf.lean        KL confidence set for an unknown small p and a two-sample interval-overlap test (≤ 4e^{−L})
PoissonRandom.lean      the KL tests with random visit counts 1..T: cost log(4T/α), vs Hoeffding's log(2T²/α)
PoissonFlip.lean        p near 1: the Poisson test on X and on 1 − X (≤ 8e^{−L})
BernKL.lean             Bernoulli relative-entropy (Chernoff–Hoeffding KL) bound P(p̂ ≥ a) ≤ exp(−N·kl(a‖p)); symmetric (binKL_symm), sharper than Poisson (poisKL_le_binKL); confidence sets, two-sample test, random counts
BennettDiff.lean        direct two-sample difference test on p̂₁ − p̂₂ (no interval overlap): weighted mgf tails (wtail, wtail_bern), exact Bernoulli log-mgf ψ_q(x) = log(1+q(eˣ−1)) − qx with variance q(1−q); unknown p via the pooled KL set; false rejection ≤ 2e^{−L} + 2e^{−A} (bern_diff_two_sample). Assumes all draws independent with one mean
BennettRandom.lean      the direct test with random visit counts: arms are prefixes of the even/odd draws of one independent sequence; union over count pairs (bern_diff_random); counts in 1..T: L = log(8T/α), A = log(4T²/α) ≤ α (bern_diff_random_alpha). Valid but conservative
Ville.lean              time-uniform (anytime-valid) bound: exponential product martingale for independent [0,1] draws (tm_martingale), Ville/Doob P(∃k≤n: M_k ≥ c) ≤ 1/c (ville), Bernoulli tilt over all m ≤ T at cost log(1/α) with no log T (ville_bern), finite grid of tilts at cost log|Λ| (ville_bern_grid)
Compression.lean        decision-relevant predictive compression: exact minimum memory = action cover number (adequate_fin_iff), pairwise bound can be strictly loose (pairwise_bound_loose), bits (bits_iff), sufficient predictive states (seq_sufficient, law_factors, card_laws_le), ε-close compression ⇒ regret ≤ 2ε (regret_le), merging costs ≥ g/2 (merge_regret_ge), forgetting and viability (approx_compression_survives, forget_safe_iff, forget_kills)
CompressionInfo.lean    entropy lower bound (ent_factor_le, ent_le_log_card, memory_ge_decision_entropy, entropy_bound_tight), causal states with zero-probability transitions (seq_sufficient_pos, law_posUpdatable, law_minimal), regret → survival budget (compression_budget, summable_compression_viable), useful compression is task-relative (useful_compression_task_relative)
CompressionCode.lean    Kraft inequality for prefix-free binary codes (kraft, kraft_code), source-coding bound (code_length_ge_entropy), expected memory code length ≥ decision entropy (safe_code_bound)
VilleTwoArm.lean        paired two-arm anytime-valid test: no arm effect ⇒ crossing prob ≤ |Λ|e^{−A} for all m ≤ T (ville_two_arm, ville_two_arm_alpha)
UsefulCompression.lean  capstone: useful compression ⇔ viability-preserving ⇔ decision-sufficient, and never merges incompatible histories (useful_compression, useful_iff_viable); full statement useful_compression_full adds: decision-equivalence merges are always useful, exact minimum size = cover number, one state useful ⇔ one action always safe (trivial_useful_iff)
Coupled.lean            ONE shared dynamical system for all five capacities (shocks, drift shifts, memory, latency-dependent Watcher, Brake gain, one-step delay, shared resources); exact decidable viability rule (viable_iff, viable_closed); interaction theorems (brake_necessary, memory_harmful, watcher_redundant, brake_harmful_nodelay)
CoupledAblation.lean    exact verdicts for all 32 capacity subsets in 7 environments; complementary_MW, substitutable_SP, similar_not_same (same behaviour, different mechanism), not_monotone, organ_necessity_relative, resources_bind
CoupledTransfer.lean    micro→macro: aggregate stays within η·L₁ of the representative unit (macro_micro_gap); viability verdicts transfer under uniform interventions (transfer_viable, transfer_intervention)
CoupledRoles.lean       formal role classification (Necessary, Helpful, Harmful, Neutral, Substitutes, Complements, MinViable) over 32 configs × 7 environments; minimal viable sets; no_capacity_always_necessary, no_universal_minimum, role_flip
CoupledStochastic.lean  random shocks: Var(response) = Σ aₜ²·Var(W) and a Chebyshev failure bound; a stable config fails with probability ≤ sfac²s²L₁/c² uniformly in time; without the Brake under delay, variance grows exactly linearly (nobrake_var_eq), so a worst-case-necessary Brake is not average-case necessary over a finite horizon (worst_vs_average); a shared pool I sustains at most I/c_min units (sustainable_count)
CoupledEndogenous.lean  co-evolving environment: a viable policy exists iff drift v ≤ r + η·X (rate_iff); depletion kills from any stock, so static viability ≠ recursive viability (depletion_kills, static_not_recursive); switching between two viable modes can diverge, dwell time 2 is safe (alternate_unbounded, dwell_two_safe); in an accelerating environment no finite income keeps up (response_lower, afford_impossible, accel_impossible)
CoupledPartial.lean     heterogeneous units: any mixture of viable configs transfers (partial_viable), one unbraked unit breaks the aggregate (partial_unstable); adaptation time = Watcher latency (adapt_exact); feedback tolerance δ < k (resist_iff), the Brake cuts it without delay (brake_resistance_nodelay)
CrossScaleLongRun.lean  non-contracting macro (L=1): per-step error η gives drift nη; no margin licenses a lifetime verdict
OpenWorld.lean          "exactly five" is not a theorem: no finite organ list is complete for an open world class; relative completeness in a closed one
OpenWorldViability.lean framework: unknown world class as hidden state (uviable_iff); switching ⊆ fixed-unknown ⊆ known class, both strict (sandwich, gaps_strict); novelty_unviable; architectures as predicates: necessity transfers to harsher worlds, sufficiency to milder (necessary_up, sufficient_down); FiveOrgan hypothesis and its refutation (fiveOrgan_refuted)
KernelBridges.lean      kernel = infinite safe run (kern_iff_run); drift and resource thresholds are exact kernels (drift_kern_iff, resource_kern_iff); product kernels (prod_kern, env_resource_kern_iff)
CapacityCost.lean       correction draws on a reserve: upkeep necessary (upkeep_necessary); fixed capacity ⇒ kernel all-or-nothing (kern_eq); buyable capacity enlarges the kernel and makes the reserve decide (reconfig_enlarges, reconf_viable, reserve_decides)
EdgeCapacity.lean       potential R − κe + pρ never increases (potential_le); p(v − ρ) ≤ R + κ(X − e) for any buying plan (capacity_necessary); exact kernel near the edge (edge_kern_iff)
ProbSandwich.lean       finite prior over world classes: no strategy beats knowing the world (pStrat_le_known); switching-viable ⇒ probability 1 (switching_one); when a strategy matches the benchmark (pStrat_eq_known_iff); identification worth 1/2 in the blind world (blind_gap)
HazardMixture.lean      per-world hazards under a prior: budget lower bounds (mix_lower, mix_budget); a world with non-vanishing hazard is lost entirely (mix_le_lose, lose_world)
IdentifyValue.lean      strategy menu: committed strategies lose their bad worlds (committed_loses); identifying the world is worth at least the least weight lost (identify_value, identify_value_all, match_example)
LearnCost.lean          cost of identification: learning loss is real (learn_loss_real); learn beats committing iff its loss is below the weight committing gives up (learn_value, learn_beats, commit_beats_learn); threshold c₀ = 1/2 in the two-world example: learn wins eventually below it, commit wins at every horizon above it (match_threshold); at c₀ = 1/2 itself commit is never worse (match_threshold_edge)
EdgeSlack.lean          buyable capacity with decay η: headroom worth κ(1−η) (capacity_necessary_eta); exact kernel where the error can reach the edge in one step (edge_kern_iff_eta); η = 0 recovers edge_kern_iff
EdgeClimb.lean          same model away from the edge: a holding strategy is sufficient everywhere (hold_sufficient); the necessary bound holds everywhere (necessary_everywhere); climbing with zero response extends the kernel backwards (climb_sufficient). Exact kernel below X − v: see ClimbKernel
UpkeepConvex.lean       capacity that costs upkeep c(ρ) per step and can be resized: a non-empty kernel needs κd + c(d) ≤ g when c has a supporting line at d (upkeep_convex_necessary)
UpkeepKernel.lean       same model: exact kernel for free buying (kern_iff_free) and for capacity at or above the drift (kern_iff_covered); otherwise a bracket of width at most p(d − ρ) (kern_bracket), and the gap is real (gap_real)
UpkeepFormula.lean      same model, affine upkeep c₀ + γρ: kernel ⊆ fixed-upkeep kernel at answer cost κ + γ for any decay (kern_le_reconf); exact closed formula without decay (affine_iff, affine_cheap_iff)
DetectSurvive.lean      joins WatcherSequential and NoveltyTransition: alarm within W with probability ≥ 1 − (L+M)/(KL·W) (detect_within, Markov tail); acting at the first alarm survives (detect_imp); two worlds: survival ≥ 1 − α − (log(1/α)+M)/(KL·W) (two_world_survive)
ExpTail.lean            exponential tail: P(no alarm within W) ≤ e^{L/2} BC^W (exp_tail); BC < 1 iff the laws differ (bc_lt_one); BC^W ≤ e^{−W(1−BC)} (tail_rate); two worlds: survival ≥ 1 − α − α^{−1/2} BC^W (two_world_exp)
ChangePoint.lean        CUSUM from time zero: false alarm ≤ e^{z−L} + k e^{−L} (cusum_false); after the change it alarms whenever a fresh test would (calarm_of_crossed); detect-and-survive ≥ 1 − (T+1)e^{−L} − e^{L/2} BC^W (change_point, change_point_alpha)
MultiChange.lean        several changes: the product law factorises (multi_factor); ∏ aᵢ ≥ 1 − ∑ δᵢ (one_sub_sum_le_prod); all changes detected and survived ≥ 1 − ∑ per-change terms (multi_change)
AgentChain.lean         one agent, state carried forward: certificate ⇒ safe every epoch (run_safe, cert_of_robust); coupled run survives with prob ≥ 1 − ∑ per-change terms (chain_survive); threshold from T ≤ T_max (change_point_horizon); upkeep instance without decay (robust_instance, instance_chain; detection not needed there: instance_no_detection)
DetectNecessary.lean    capacity purchase required: no purchase ⇒ failure for every policy (no_buy_fails); exact alarm deadline (alarm_late, alarm_early, blind_exact); time-varying certificate with pending purchases (ncert) ⇒ chain bound (nchain_survive); concrete instance with κ > 0 meeting all conditions, window tight (inst_cert, inst_late)
ValueOfInfo.lean        two worlds: if the quiet world cannot afford the other's capacity (g_A < c₁w_B), no plan fixed in advance survives both (no_blind_plan), even if they agree for T steps (no_blind_plan_at); instance with information survives both (instA_hold, instB_cert, inst_no_plan); every surviving policy acts differently after the switch (policy_must_differ, inst_policy with one income rule)
AnytimeDetect.lean      history-dependent observations, weighted Shiryaev–Roberts detector: false alarm ≤ 1/A at every horizon (fa_le, fa_anytime); miss ≤ β^n/√M (miss_le, miss_first); joint ≤ 1/A + √(A(T+1)(T+2))β^(W+1) for every change time (bad_le, bad_anytime); loss and agent versions (outcome_le, agent_anytime)
GrowState.lean          growing state: kernel of side-by-side components = product of kernels, any index set (kern_pi, grow_iff, new_doomed); shared budget: n components at cost c on income g viable iff nc ≤ g (budget_empty, budget_full); interacting components: robust invariant sets compose when inputs stay in tolerance (compose); interaction can collapse the box to the origin (weak_coupling, strong_coupling); components added during the run (growSys: grow_kern, grow_doomed) with upkeep and interaction (paidSys: paid_viable, paid_doomed; crowding: crowd_viable, crowd_doomed); unknown arrivals (paid_uniform), decline/retire (opt_viable, opt_doomed), learning a newcomer's type (learn_new, sign_learn, sign_blind)
Integrated.lean         one agent: dependent observations, anytime detector, capacity upkeep, sensing cost, growing components; one failure bound (integrated_survival); never switching fails (never_detect_rise, never_detect_drop); fixed preparation fails (fixed_fails); instance with all three (inst_survival, inst_fixed_fails, inst_never_detect_fails)
AdaptiveSense.lean      choosing when to sense: a sensing period is one Integrated step (blk_eq, sense_survival, between_safe); too dense (dense_fails) and too sparse (sparse_fails) both fail, instance where only period 2 survives; any history-dependent switching rule has false + missed switches ≥ ρ^(2n)/2 (test_lower, adaptive_lower)
Forever.lean            infinitely many changes: windows and quiet lengths may differ per change (runV, CertV, agent_chain_var); total failure ≤ ε for every horizon when the per-change terms sum to ≤ ε (agent_forever); growing windows achieving this exist for every ε > 0, β < 1 (windows_exist); a fixed window makes the sum grow linearly (bound_floor, fixed_window_sum)
IntegratedGrow.lean     the integrated theorem (unified): components in the state (arrivals on any fixed stream, interaction, per-component cost, cap with declining, hidden types learned after one step), sensing every q+1 steps at cost σ, reserve, capacity switched at the detector's alarm, infinitely many changes with total failure ≤ ε; each budget condition needed (deficit_fails, sparse_fails); instance meeting every condition for every arrival stream (inst_forever)
Domains.lean            linear income: closed-form survival conditions (lin_survival); one inequality decides between adapt-or-fail (lin_fixed_fails, lin_adapt_needed) and nothing-to-detect (lin_no_adapt_needed); readings for a cell, a firm and a public agency (interpretations, no data)
TwoStageSense.lean      observation-adaptive sensing: randomized adaptive sensing-and-switching lower bound ρ^(2k)/2 across two worlds (rand_sense_lower, two_world_rand_lower, two_world_rand_max); two-stage patrol + burst sensing with anytime exponential supermartingale reserve solvency (solvency_anytime, patrol_bound, two_stage_world1, two_stage_physical); strict separation proving adaptive sensing beats every fixed sensing period (adaptive_beats_all_fixed: ≤ 1/256 vs ≥ 1/64 or bankruptcy)
OpenWorldUnified.lean   unknown post-change laws via mixture Shiryaev–Roberts detection (mix_fa_anytime, mix_bad_anytime, mix_agent_forever, mix_windows_exist); multi-step observation-inferred hidden newcomer types via belief sets (belief_ok, polB_blind, multistep_beats_onestep); adaptive state-reacting arrival adversary and regime-dependent component retirement (retire_necessary) joined in one indefinite-viability theorem (unified_open_world) with non-vacuous boom/bust instance (inst_open_world, inst_open_world_satisfiable, inst_no_retire_fails)
AnytimeChain.lean       several changes, anytime detector restarting at each alarm, dependent observations across epochs: failure ≤ ∑ per-epoch bounds (post_le, pre_le, idle_le, chain_le); agent with certificate through all epochs (agent_chain)
NoveltyTransition.lean  demand jumps and is detected after w steps: earlier detection never hurts (survives_mono); a finite deadline exists (deadline); holding at the band edge tolerates no delay (edge_no_delay); without decay the tolerable delay is margin over new demand (deadline_zero); exact transition when buying is free (transition_iff_free)
SharedReserve.lean      two agents, one reserve: viable iff κ(d₁ + d₂) ≤ g (shared_necessary, shared_sufficient); each agent's own condition is not enough (each_not_enough)
Predict.lean            Bayes mixture regret ≤ log(1/prior) at every horizon (mix_regret, uniform_regret); noiseless identification needs ⌈log₂|Ω|⌉ probes (identify_steps) and costs survival (identify_cost); (1−e)^k thresholds (window_high, window_low)
MaxEntropy.lean         entropy ≤ log|Ω|, attained by the uniform prior; price_of_not_knowing puts the three appearances of log|Ω| in one statement
Witness.lean            a class that fits every sequence has the loss of a fair coin (narrator_eq_coin); choosing among K tests after looking costs a factor K (holdout_union, tight: holdout_tight); sham controls cancel an additive placebo term (sham_cancel, no_sham_bias)
CountableWorlds.lean    countably many worlds: hazard budgets, lost worlds and the survival limit carry over (cmix_budget, clos_world, cmix_limit); identification is only partial, but any prior mass 1 − δ is identified in finitely many probes (identify_most, informed_lower)
JointStrategy.lean      how long to probe: T probes identify iff T ≥ ⌈log₂|Ω|⌉ (feasible_iff); survival is best at exactly that length (optimal_length, best_survival)
IdentifyAverage.lean    adaptive probe trees: expected probes ≥ prior entropy in bits (entropy_le_expected_length, via Kraft); expected hazard ≥ c₀·H(p)/log 2 (expected_hazard)
IdentifySurvival.lean   expected survival of identification ≤ 2^(−s·H_α(p)) (Rényi order α = 1/(1−s); survival_holder, via Hölder and Kraft); uniform prior gives n^(−s) (uniform_survival)
IdentifyShannon.lean    converse of Kraft (kraft_converse); a probe tree within one probe of the entropy exists (shannon_code, optimal_within_one)
NoisyProbe.lean         probes flipped with probability ½: no strategy beats guessing the likeliest world (noisy_half_no_gain, guess_attains)
NoisyProbeBound.lean    flip probability ε ≤ ½: any strategy succeeds with probability ≤ (2(1−ε))^T·max p (noisy_bound, probes_needed). A counting bound, weaker than Shannon's 1 − H₂(ε) bits per probe, which is not proved
GoodRegulator.lean      finite Conant–Ashby: among regulators minimising outcome entropy some is a deterministic map S → R (deterministic_le, optimal_model_exists, optimal_support_const); not every optimal regulator is one (optimal_not_model)
InternalModel.lean      discrete linear internal model principle: exactly tracking a^k forces a to be an eigenvalue of the internal dynamics (internal_model); s tracked generators need dimension ≥ s (internal_model_family)
EscapeKernel.lean       the filled Julia set of z² + c (‖c‖ ≤ 2) is the viability kernel of the radius-2 disc (filled_eq_kern); a perturbing world can only shrink it (noisy_sub_filled)
ClimbKernel.lean        exact kernel below the edge at zero slack: a potential bound is necessary at every horizon (climb_necessary); viable iff the bound holds at the landing horizon and the landing capacity is affordable by then (climb_kern_iff_buy; timing_necessary): climb with no response, buy on the last step, land
DecayValue.lean         exact capacity kernel at positive slack with decay (0 < η < 1, κ < p, d ≥ 0): kernel = |e| ≤ X plus one weighted sum along an explicit plan (greedy, deadline, or capped-then-overshooting greedy), proved optimal by complementary slackness with explicit dual weights (decay_exact; deadline_exact, capgreedy_exact, greedy_exact)
InducibleCapacity.lean  switch capacity off when demand is low, latency L to re-induce: episode safe iff L(d₁ − d₂) ≤ X (episode_safe_iff); inducible saves c(d₁ − d₂)(L + U) per cycle (saving); each policy can be the only survivor (inducible_wins, constitutive_wins); longest latency X/(d₁ − d₂) (max_latency)
MurrayLaw.lean          Murray's law: optimal radius iff r³ = KQ (opt_iff_cube); r₀³ = Σ rᵢ³ at junctions (murray); a segment is optimal iff it senses one fixed wall shear, so the local rule is the global optimum (network_opt_iff)
MurrayGeneral.lean      general exponents: transport W·r^(−m), upkeep B r², weighted AM–GM minimum (cost_min); branch law r₀^α = Σ rᵢ^α with α = (m+2)/p (branch_law); laminar α = 3, rough 7/3, Blasius 27/11
SurvivalSelection.lean  selection by survival: survivor mean shift = Cov(surv, z)/P(survive) (select_shift); a necessary trait fixes in one round (necessary_fixes); a rise shows correlation, not necessity
TuringInstability.lean  2×2 reaction–diffusion: stable when mixed, some mode unstable iff Dv a + Du d > 0 and (Dv a + Du d)² > 4 Du Dv det J (turing_iff); equal diffusion never destabilises; the inhibitor must spread faster (inhibitor_faster)
GoldenEdge.lean         delayed-brake edge kEdge d = 1/(longest diagonal of the regular (2d+1)-gon) (kEdge_eq_inv_diag); kEdge 2 = φ⁻¹ (kEdge_two_golden); kEdge 3 is a root of x³ − x² − 2x + 1 (kEdge_three_cubic)
Stacking.lean           towers of levels: the bottom implements every level (tower, tower_viable); n units meet demand D iff D ≤ nc (meet_iff); capability profiles: drop an organ loses a world iff it is the only one serving some demand (drop_loses_iff)
StackClosure.lean       organs built from the level below by a rule B: monotone B never loses organs (lvl_mono); with finitely many kinds the organ set stops changing after ≤ |Org| levels (stabilizes); under "skin needs slow memory below" a missing organ propagates up (missing_propagates, missing_kills_next); capacity ≥ c₀·2ⁿ (cap_tower_ge)
Nesting.lean            cell → animal → mind → society with the five named organs: a five-organ cell gives five at every level (all_five_everywhere); a cell line without slow memory has no skin above (amnesiac_no_skin). The build rule is a hypothesis
ReflexiveFive.lean      any system: in the kernel iff some policy keeps every reachable state safe (unexploitable_iff); outside it every policy is exploited (exploited). Coupled model: all five features ⇒ every configuration missing a function fails (all_features_all_functions); one row per feature (change_row, drift_row, exposure_row, delay_row, overload_row); rows not one-to-one (rows_not_one_to_one)
LearnOnce.lean          viability monotone in world features: viable in E₂ ⇒ viable in every easier E₁ (viable_mono); the full five survive every admissible world easier than hostile (learn_once, five_everywhere_easier)
Theatre.lean            a monitor the policy ignores changes no reachable state (theatre_reach, theatre_lift); full observation: kernel unchanged (full_obs_kern, monitor_cannot_save); partial observation: a monitor can be necessary (partial_obs_monitor_needed)
Gradient.lean           budget, not a sixth organ: zero budget ⇒ only the empty configuration (no_budget_no_organs, no_gradient_no_organs); hostile world survivable iff income ≥ 1/2 (hostile_survivable_iff); Carnot bar T_h/T_c ≥ Q/(Q − c) (min_gradient, hostile_min_gradient). Carnot cap assumed
WatcherKL.lean          stale code costs KL(p‖q) per step (excess_eq_kl, kl_nonneg, kl_eq_zero_iff); Watcher worth it iff c < (T − d)·KL (watcher_worth_iff); no shift, no Watcher (no_shift_no_watcher); a long horizon makes any shift worth watching (shift_makes_watcher_worth)
WatcherTest.lean        the Watcher as a d-sample likelihood-ratio test: false alarm ≤ e^{−L} (false_alarm); miss ≤ e^{L/2}·BC^d (missed_detection); BC ≤ 1, < 1 after a shift (bc_le_one, bc_lt_one, miss_eventually_small); E[llr] = d·KL (llr_mean); worth it iff c < (1 − β)(T − d)·KL (test_worth_iff, worth_of_test)
WatcherSequential.lean  sequential LLR test: Wald's identity (wald); expected delay × KL ≤ L + M (overshoot, delay_bound); false alarm ≤ e^{−L} (false_alarm_seq); L = log(1/α) gives d ≈ log(1/α)/KL (alpha_test); Watcher worth it if c < T·KL − log(1/α) − M (worth_of_sequential); recursions = explicit product-measure sums (alarmP_eq, steps_eq)
MaxSpend.lean           an affordable extra Brake kills a viable configuration without delay (spend_more_dies, more_is_not_better); below the price of all five, maximum spending is never viable while the empty configuration survives (poor_empty_survives)
OverAdaptation.lean     capacity bought for a drift d₁ that switches to d₂ < d₁ after T steps and cannot be sold: survives iff T(d₁ − ρ) ≤ X and cρ ≤ g (survives_iff); full adaptation dies when cd₁ > g although it looks fine over a short horizon (full_adaptation_dies, full_adaptation_short_run); adapting only to d₂ dies once T(d₁ − d₂) > X; the surviving amount is interior (interior_optimum); a sooner switch needs less (sooner_switch_easier); with reversible capacity the reserve survives (reversible_reserve)
BarrierPricing.lean     discrete Feynman–Kac on a binomial tree: backward induction = sum over paths (back_eq_paths); a knock-out barrier is the viability filter as a path weight (knock_eq_paths, knock_le_back)
SpotlightEntropy.lean   entropy information cost: softmax optimal, payoff loss ≤ λ log n, never a perfect spotlight; random error costs ≤ 2C·E[e]
SkinStochastic.lean     random disturbances: in-window exit ≤ tail P(|d|>D); summable tails viable forever; fixed unbounded noise kills every skin
WatcherDiscernSpill.lean  discerning compliance q₊/q₋ + spillover s; sham gain = s(1−p) − q₋p, honest gain = q₊(1−p) − sp; reproduces all four v6 arm gains exactly
SkinSelective.lean      two channels (nutrient/threat), filter leakage λ: feed-and-protect window iff ρmin(Dn+λDt) ≤ (1−μ)K; selective filter can succeed where every uniform skin fails
FiveOrganAgent.lean     capstone over five failure channels (brake, skin, two-speed, history memory, spotlight); all in window ⇒ P(stay) ≥ 1 − c_B|x₀|/(1−|g−b|); any one out of window ⇒ death
CanonicalAgent.lean     capstone over the canonical five organs: Skin, Memory (two sub-demands merged; merged survival = product), Spotlight, Brake, Watcher (own demand: residual error e·rⁱ); all in window ⇒ P(stay) ≥ 1 − (c_B|x₀|/(1−|g−b|) + e/(1−r)); any organ out of window, or a static Watcher, ⇒ death
MemoryRandom.lean       random environment: two look-alike histories with positive probability wear down any memoryless agent at rate ≥ c·min(μ₁,μ₂)
WatcherDiscerning.lean  compliance q₊/q₋: ignoring wrong flags makes any Watcher harmless; sham helps iff q₊/q₋ beats base odds
SpotlightNoisy.lean spotlight on estimated relevance: loss ≤ 2Ce; beats uniform iff margin > 2e
TwoSpeed.lean     one EMA rate can't both track change and ignore noise; two rates can
SensingRate.lean        counting threshold: some M-message strategy keeps |x| ≤ r forever iff |a|·r + M·d ≤ M·r (`forever_iff`; r = 1 gives M ≥ |a|/(1−d))
ControlEntropy.lean     Touchette–Lloyd-type bound: closed-loop entropy reduction ≤ best open-loop reduction + mutual information (`touchette_lloyd`)
GrowthValue.lean        growth with side information ≤ blind growth + mutual information (`value_le_mi`); with individual (not shared) information the gain can exceed it (`indiv_beats_mi`)
KnownStart.lean         with disturbance d > 0, knowing the start does not lower the threshold (`known_start_iff`)
Scrambling.lean         adversarial message scrambling survivable iff |a|r + d ≤ r (`scramble_iff`); random scrambling with rate η: counting survives w.p. ≥ (1−η)^(k+1), while if blind survival is impossible every strategy can be held to ≤ 1−η (`separation`)
DataRate.lean           scalar data-rate theorem, noise-free: uniform stabilisation with M messages iff |a| < M (`stabilise_iff`; lower bound by volume, upper bound by zooming)
RecursiveViability.lean  viability kernel of a general agent–environment system: a history-dependent strategy survives every admissible future iff the state is in the kernel (recursive_iff); memoryless feedback suffices when the state is observed; a safe move that leaves the kernel cannot be repaired (leave_doomed)
ResourceEcology.lean    chosen consumption and restoration of a regenerating stock: viable iff (1+γ)q₀ + γS₀ ≥ (1+γ)m(1+β/γ) (sustain_iff); tipping and rescue
ModelRevision.lean      candidate-model elimination: < card errors if the truth is in the class, ≤ log₂ card with majority vote; an empty class proves inadequacy (inadequacy_detected), but inadequacy can stay undetectable up to any horizon; no universal predictor; unrestricted novelty kills
MultiAgentEvolution.lean other agents as world moves: an individual guarantee gives a joint one, the converse fails (cooperation_needed); agreements never shrink the kernel
GenerativeSelf.lean     belief-set world–self model: corrected belief is sound and exact; with imperfect observation, viability ⇔ the prior is in the belief system's kernel (viable_iff_belief_kern); sensory correction and a joint world–body belief can each be necessary
EvolutionaryTrap.lean   learning only by approaching: hot stove (an agent that stops approaching cannot notice change); escaping every trap ⇔ approaching forever in the always-bad world; no free escape without income
AdaptiveCompression.lean accounting for kept features: when tracking pays (full_breakeven), when revising one feature beats tracking all
ViabilityUndecidable.lean viability of computable finite-description systems is undecidable and not even r.e. (viability_not_re); failure is r.e.; finite systems are decidable
PriceFisher.lean        Price equation; Fisher's fundamental theorem (w̄(w̄′−w̄) = Var w, mean fitness never falls); replicator = Bayes update
Consensus.lean          averaging with a stochastic matrix (all weights ≥ δ): spread contracts by 1−2δ per step, so opinions converge (consensus)
Allocation.lean         allocating a scarce budget across outcomes: Gibbs/Kelly, betting q = p maximises log growth (kelly); Jensen for log
Homeostasis.lean        set-point control: proportional control leaves a steady offset; integral control removes it, error (1−k)^t e₀, converges iff |1−k| < 1, over-gain fails
Variety.lean            Ashby's law of requisite variety: |D| ≤ |R|·|outcomes|; perfect regulation needs as many responses as disturbances
ErrorThreshold.lean     Eigen error threshold for a master sequence: σq < 1 ⇒ extinction; σq > 1 ⇒ persistence at x* = (σq−1)/(σ−1); maximum genome length
SystemsMath.lean        connects the classical results to the viability kernel: a regulator with band B survives disturbance δ iff δ ≤ B (band_kern, unregulable_empty); integral control and consensus as viable trajectories; master-sequence viability above and below the error threshold
FiniteEntropy.lean      Shannon entropy on finite types: 0 ≤ H ≤ log card, grouping, Fano, entropy of i.i.d. words, invariance under bijections
NoisyCapacity.lean      noisy probing with adaptive probes: success · log n ≤ T(log 2 − H₂(ε)) + log 2 (weak converse, Shannon rate)
ShiftAnnihilator.lean   asymptotic internal model: tracking a non-decaying mode aⁿd₀ up to a vanishing error forces a to be an eigenvalue; distinct tracked modes ≤ dim
ReserveShift.lean       reserve is an accumulator: more income or reserve never hurts; per-step slack s is worth at most n·s of up-front reserve (zero-slack conditions transfer)
LinearStability.lean    ‖A‖ < 1 ⇒ orbits → 0; eigenvalue |μ| > 1 ⇒ unbounded orbit; C¹ map with ‖DF(x*)‖ < 1 has a local attractor
VolumeContraction.lean  linear maps: μ(Aᵏ s) = |det A|ᵏ μ s; |det A| < 1 squeezes volume to 0; invariant finite-volume sets are null
JacobianContraction.lean nonlinear maps: |det f′| ≤ c on s ⇒ μ(f s) ≤ c μ s; dissipative invariant finite-volume sets are null
GrowthRate.lean         Gelfand: ‖aⁿ‖^{1/n} → spectral radius; any rate above it is eventually beaten
Bifurcation1D.lean      saddle-node (x′ = μ + x²), pitchfork (x′ = μx − x³) with stability, logistic 2-cycle for r > 3
HopfLinear.lean         Hopf normal form: eigenvalues μ ± iω; ρ′ = 2ρ(μ − ρ); stable circle of radius √μ for μ > 0, none for μ ≤ 0
KuramotoTwo.lean        two oscillators: locking iff |Δω| ≤ 2K; locked state stable; phase slip otherwise
KuramotoN.lean          N oscillators: locked frequency = mean ω; locking needs |ωᵢ − Ω| ≤ K, so spread > 2K forbids it
SlowFast.lean           fast variable relaxes to the quasi-steady state at rate |a|
SlowTracking.lean       with a drifting slow variable the fast one tracks it within |b|η/((1−a)(1−|a|))
PowerLaw.lean           scale invariance ⇒ power law; unique similarity dimension D = log N / log(1/r); Cantor log 2/log 3
Phyllotaxis.lean        golden angle 2π/φ² = (2 − φ) turns; never exactly aligns; F(n+1)/F(n) → φ
GoldenApprox.lean       |qφ − p| ≥ 1/(1 + |q|√5): the n-th leaf stays ≥ 1/(1 + n√5) turns from alignment
EntropyProduction.lean  σ = Σ(v⁺ − v⁻) log(v⁺/v⁻) ≥ 0, = 0 iff detailed balance
Autocatalytic.lean      RAF sets: closure, unions of RAFs are RAFs, unique maximal RAF
DivisionArea.lean       sphere arithmetic of division: daughters need 2^{1/3} × the mother's membrane; membrane must outpace surface growth
FreeEnergy.lean         Gibbs inequality; F = KL(q‖posterior) − log p(y) ≥ −log p(y), equality iff q is the posterior
ControllerModel.lean    Francis–Wonham, error-driven form: vanishing error + output carrying a non-decaying mode aⁿ ⇒ a is an eigenvalue of the controller's own map
KuramotoLock.lean       N oscillators: a locked state exists when 4M ≤ √3 K (M = max frequency offset); critical coupling lies in [M, 4M/√3]
GoldenSharp.lean        Fibonacci: F(n)·|F(n)φ − F(n+1)| → 1/√5, so the golden bound's constant is sharp
Hurwitz.lean            Hurwitz: every irrational ξ has p/q arbitrarily close with |ξ − p/q| < 1/(√5 q²); √5 cannot be raised for φ
Liouville.lean          det(exp A) = exp(trace A); linear flows scale volume by exp(t·trace A); negative trace ⇒ invariant sets have volume 0
FastSlowFlow.lean       continuous time: ε x′ = y − x with |y′| ≤ L ⇒ |x − y| ≤ e^{−t/ε}|x₀ − y₀| + εL
SlackHover.lean         income above upkeep: more income never shrinks the kernel; the error can be held below the edge; strict enlargement example
TwoStageSense.lean      randomized adaptive sensing lower bound; two-stage patrol/burst sensing with anytime supermartingale solvency; strict separation over all fixed sensing periods
OpenWorldUnified.lean   mixture SR detector for unknown post-change laws; multi-step belief-set hidden-type learning; state-reacting arrival adversary; component retirement; unified boom/bust instance
AdaptiveForever.lean    anytime two-stage sensing with logarithmic burst schedule, unaligned change times, drift-tracking reserve solvency, and indefinite multi-change bound
CompositeNoisy.lean     general Chernoff exponent s ∈ (0,1) strictly beating Bhattacharyya; unknown uncountable pre-change laws via dominating envelopes μ ≤ q; noisy stochastic hidden-type inference
ChernoffLower.lean      tight Chernoff–Stein converse for batch tests and arbitrary randomized sequential stopping rules
AdaptiveIdentify.lean   optional-stopping Bayesian identification; exact finite-time impossibility on uncountable [0,1]; finite-sample ε-net identification
UpkeepConvexFormula.lean exact greedy viability kernel for arbitrary convex non-decreasing upkeep at η = 0; sharp counterexamples for concave upkeep and convex upkeep with decay
GrandUnified.lean       multi-attempt patrol confirmation + Stage-2 Envelope-Mixture-SR; grand unified open-world theorem; endogenous optimal cap and sensing-period design
InfiniteSurvival.lean   Ionescu–Tulcea probability measure trajLaw on infinite trajectories ℕ → Ω; finite-prefix bridge; limiting infinite-horizon reactive-environment survival theorem ∃ π, ∀ E ∈ ℰ, P(SurviveForever) ≥ 1 − ε
InfiniteSurvivalSharp.lean history-reactive post-change adversary upgrade; concrete non-vacuous numerical instance; sharp failure boundaries (β → 1⁻, countable Θ = ℕ prior, reserve/jump shortfalls); countable ℕ alphabet finite binning and blind-fiber obstruction
BrakeDelayDiverge.lean  explicit divergence for every d ≥ 1 and k > kEdge d from impulse, basis and nonzero constant starts; decaying nonzero starts for d ≥ 2
McMillan.lean           Karush–McMillan inequality for arbitrary uniquely decodable codes over finite alphabets
NoisyCapacityGeneral.lean general non-uniform prior Fano–Shannon converse and BSC(ε) random-coding achievability with Gallager cutoff factor
StochasticLimits.lean   exact TwoSpeed EMA stationary variance η σ²/(2−η) and GrowthValue weak law of large numbers via Chebyshev
WaldUnbounded.lean      general measure-theoretic unbounded Wald's identity and unbounded-horizon sequential Watcher limits
InternalModelFeedback.lean closed-loop Francis–Wonham internal model necessity via plant minimal-polynomial elimination; constructive deadbeat and structurally stable tracking
ClassicalKernelBridges.lean 2×2 and 3×3 Routh–Hurwitz criteria; direct viability-kernel bridges for Kuramoto, Turing, Liouville, FreeEnergy, FastSlow, EntropyProduction and Autocatalytic RAF
Audit.lean        #print axioms for every theorem
```

## Coupled recursive viability

The `Coupled*` modules put Skin, Memory, Spotlight, Brake and Watcher into **one** shared system
and decide viability exactly for all 32 subsets. Main results:

* **No capacity is necessary everywhere, and no subset is minimal everywhere**
  (`no_capacity_always_necessary`, `no_universal_minimum`). A capacity is necessary in one
  environment and harmful in another (`role_flip`): the Brake is required under delay, yet without
  delay it cuts the tolerable destabilising feedback from δ < 1 to δ < ¼.
* Capacities can be complements (Memory needs the Watcher after a shift) or substitutes (Skin or
  Spotlight under a deadbeat shift). Matching behaviour does not identify the mechanism
  (`similar_not_same`).
* **Cross-scale:**
  * uniform interventions transfer from unit to aggregate within a proved margin;
  * so does any mixture of viable configurations (`partial_viable`);
  * in the worst case, one unbraked unit among N suffices to break the aggregate
    (`partial_unstable`).

These are theorems about the stated model. "Necessary" here is mathematical necessity within the
model's environment class, not an empirical claim.

### Simulations (`analysis/`)

Pre-registered radCAD and NumPy simulations test the theorems' average-case and stochastic
versions. No theorem depends on them. Pre-registration timestamps are **local only**: files were
frozen with `chmod 444` and SHA-256 hashes before each confirm run, and no third party timestamped
them. `sh analysis/reproduce.sh` checks the hashes and runs the self-tests. `sh analysis/reproduce.sh full`
reruns the main confirm experiments (about 26 h on a laptop, almost all of it the stochastic
confirm). Pinned versions are in `analysis/requirements.txt`.

* `analysis/coupled/`: average-case tests of the 32-configuration results. **Some hypotheses were
  falsified.** Worst-case necessity did not always appear as average-case necessity. See the two
  `RESULTS_*.md` files.
* `analysis/coupled_stochastic/`: all 32 configurations under randomly drawn environments
  (shocks, regime shifts, Watcher false positives and false negatives with latency, delay,
  resources and costs, heterogeneity, coupled populations with failure propagation). It
  distinguishes worst-case, average-case and practical (cost-adjusted) necessity. It also includes
  an independent scalar re-implementation and a real-environment test (FRED VIX and dollar-index
  disturbances, fetched by `fetch_fred.py`, with a **simulated** agent).
  * Confirm result: 16 of 21 hypothesis rows (18 of 23 scored criteria) passed on 600 new
    environments, a wider scaling grid and the held-out second half of the FRED series. The
    Brake phase boundary, the diffusive law, the Chebyshev/AR split and coupling rescue replicated.
    H6 (Memory×Watcher) passes; H7 and H8's latency trend failed again. H4b failed: all six
    ρ = 0.8 ratios are 0.719-0.787, so the persistence factor is biased there (only two cells
    cross the 0.75 bar). H12 failed its pass rule, and the dev funding-order claim is withdrawn;
    it is **not** shown to be reversed (difference −0.058, bootstrap 95% interval [−0.120, +0.001],
    Mann-Whitney p = 0.20). The H10a correlation comes wholly from χ = 0.8 and does not show that
    neighbour support dominates. H13a failed in dev and passed in confirm, so it did not
    replicate. "18 of 23" splits two passing rows; the solid figure is 16 of 21. Corrected
    2026-11-25; see the corrections at the top of `RESULTS_stochastic_2026-11-24.md`.
* `analysis/coevolution/`: the environment co-evolves with the agent (`CoupledEndogenous.lean`).
  * Confirm result: 11/11 pre-registered tests passed. The thresholds were set after a dev run in
    which everything already passed, so this is a replication on fresh noise, not a high-risk
    prediction. Several tests mainly check the theorems.
  * Findings: noise lowers the survivable drift below the Lean threshold; niche shaping raises it;
    depletion kills statically viable agents at the closed-form time; investment in capacity has an
    interior optimum in an accelerating world; and an Ashby-style reconfiguration rule beat the
    two fixed agents tested under regime flips in all 20 cells (an earlier claim that it beats
    every fixed configuration is withdrawn). Corrected 2026-11-25; see
    `RESULTS_coevolution_2026-11-23.md`.

* `analysis/sensing/`: sensor scrambling with the message threshold M* predicted from `SensingRate`
  **before** any dev output (`PREDICTIONS_before_dev_2026-11-26.md`, hashed). Confirm on three fresh
  seeds: **4 of 9** predictions passed. M* was exact for learners in three of four cells, but one
  class-D seed needed M* + 2 (P2 failed), and memory helped nowhere it was predicted to (P3, P5, P6, P8
  failed). See `RESULTS_sensing_2026-11-26.md`.
* `analysis/emergence/`: evolved controllers (free, cost-penalised, fixed 8-unit, 2-unit, no-selection
  drift) against the fixed five-organ architecture in six single-pressure worlds and their mixture.
  Thresholds were chosen after four dev seeds; confirm on five fresh seeds: **11 of 12** passed.
  * Only two capacities separated architectures: memory under a hidden actuator sign (ablation
    costs about 0.8 survival) and the Brake under delay (about 0.9). Elsewhere one unit sufficed.
  * Evolution in the mixed world never found the memory function (all 20 nets ≤ 0.26 on the hidden
    sign), which accounts for the five-organ agent's 0.10-0.13 lead there.
  * **E4 failed**: evolved nets that solved the hidden sign mostly ignored the cue and used an
    action-outcome memory instead. The naive one-organ-per-pressure mapping was refuted, as
    predicted (no Watcher needed against a lying sensor, no Skin against bursts).
  * No arm reorganised within a lifetime after the sign flipped, so recognising that a
    representation is inadequate was **not** tested. See `RESULTS_emergence_2026-11-26.md`.

* `analysis/open_ended/`, `generative_self/`, `trap_learning/`, `adaptive_compression/`,
  `access_battery/`: toy-world experiments for the newer modules.
  * Open-ended recursive viability: **6 of 12** passed (no dev run). Parameter learning alone did
    not cope, monitoring never paid for a reviser, Watcher × reviser interfered, and a generalist
    configuration existed.
  * Learned world–self model: 8 of 9 (G3 failed). Evolutionary traps: 12 of 13 (T8 failed). Access
    battery: 7 of 8 (B7 failed). Adaptive compression: 9 of 9.
  * Those last four had thresholds set after dev runs, so they are replications, and several rows
    hold by construction. See each `RESULTS_*.md`.

Limits: every model is low-dimensional with stated noise. Nothing in the simulations validates the
theory on a real organism, firm or institution. For the real-system tests, see the next section.

## Readings of the integrated model: cell, firm, agency (no data)

`Domains` takes income linear in served demand, `G v = g₀ + g₁ v`, with demand in `[lo, hi]` and at most `N`
components. Then the integrated agent's conditions are explicit inequalities in seven quantities, and one
inequality sorts systems:

* `κ hi + c m + σ ≤ g₀ + g₁ lo`: full capacity is affordable at low demand; holding it forever is safe and
  there is nothing to detect (`lin_no_adapt_needed`);
* `g₀ + g₁ lo < κ hi + c m + σ`: every fixed capacity fails in one of the two worlds (`lin_fixed_fails`); a
  detecting agent survives with the failure bound when matched operation pays and `T₀` quiet steps fund
  `W + 1` blind ones (`lin_survival`, `lin_adapt_needed`); sensing too often or too rarely fails
  (`AdaptiveSense`).

| quantity | cell (diauxic shift) | firm | public agency |
|---|---|---|---|
| `v` demand | flux of the available substrate | orders | caseload |
| `k` capacity | enzyme level for that substrate | staff / plant | caseworkers |
| `g₁` | yield per unit flux | margin per order | appropriation per case |
| `g₀` | income independent of the switch | fixed revenue | base budget |
| `κ` | synthesis and upkeep per enzyme unit | cost per capacity unit | salary per caseworker |
| `c`, `n` | cost per expressed pathway | fixed cost per product line | overhead per mandated program |
| `σ` | cost of the regulator / sensor | market research | statistics and audits |
| reserve | stored energy | cash | budget balance |
| `X` | tolerable unprocessed load | backlog limit | backlog limit |

These are interpretations. **They are not measurements, and no prediction from them has been tested.** The
proved statements are about the model; whether a cell, firm or agency satisfies its assumptions (linear
income, bounded jumps, changes the observations can separate with a uniform Bhattacharyya bound, a known
component schedule) is an empirical question. A test would need, for one kind of system: measured `g₀, g₁, κ,
c, σ` and demand range per unit; a pre-registered split into units where the sorting inequality holds and
where it fails; and an outcome (keeps capacity fixed vs. regulates it; survival after demand shifts)
compared with a rival model, for example plain cost-benefit without detection. One existing result is
consistent with the sorting after the fact: on Keio growth rates, deleting a capacity the medium does not need
gives no gain, which fits a cell that switches unneeded capacity off (next section). That observation was
not a test of this prediction and does not count as one.

## Tests on real systems (mapped capacities)

Twelve pre-registered tests map model capacities onto measured quantities in real systems. Each
pre-registration was frozen (`chmod 444`, SHA-256) before the outcome data were read. Each used a
dev/confirm split, and its script was hashed before the confirm run. Timestamps are local only. **A
fail falsifies the prediction under that mapping. It does not say whether the mapping or the theory
is at fault.** "Lean-verified" never applies to these results.

| System | Directory | Sanity check | Theory predictions |
|---|---|---|---|
| US banks, FDIC 2001–2026 | `analysis/real_banks/` | pass | **all 6 fail** (B1, B1c, B2, B3a, B3b, B4). The Brake U-shape is inverted: the middle brake-gain tercile fails most. The time-to-death slope is 0.19, not 1 |
| US listed firms (Lombardo et al. 2022) | `analysis/real_firms/` | pass | **both fail** (F1, F2) |
| *E. coli* Keio, keyword mapping (Fitness Browser) | `analysis/real_ecoli/` | **fail** | E1 pass (close to known biology); E2 and E3 fail. The instrument failed its sanity check, so none of these count |
| *P. stutzeri* RCH2, curated SEED mapping (unseen organism) | `analysis/real_ecoli/` (`*_rch2_*`) | pass | R3 **passes** (p = 0.017: cell-wall genes are needed more than regulation genes under persistent stress). R1 passes marginally (p = 0.0498). R2 **fails** again: regulation and sensing genes matter more for nutrient switching than for stress, which replicates E2. R3 did **not** replicate (next row) |
| *Marinobacter* HP15 and *Phaeobacter* DSM 17395, same curated mapping, pre-registered replication | `analysis/real_ecoli/` (`*_repl_*`) | pass, pass | **R3 fails to replicate** (p = 0.42, 0.054). **R2 fails in both**, so it is refuted in all four organisms. R1 is mixed (0.034, 0.084) |
| 16 further bacteria, held out, revised predictions (chosen post hoc on the four organisms above) | `analysis/real_ecoli/` (`*_multi_*`) | pass in all 15 eligible | **H1 passes**: regulation genes are needed more on new carbon or nitrogen sources than other genes (12 of 15 organisms, sign p = 0.018; small effects, 5 of 15 pass alone). **H2** (cell-wall genes stress-specific, 7/15) and **H3** (crossover, 10/15) **fail** |
| 20 bacteria, capacity cost (knockout grows better where the capacity is not needed) | `analysis/real_ecoli/` (`*_cost_*`) | pass in 9 of 15 | **C1 and C2 fail** (7 of 9 each, sign p = 0.090). The flagella sanity check failed in 6 organisms, so the proxy is weak |
| Yeast deletion collection, growth rates in 28 nutrient conditions (VanderSluis et al. 2014), GO slim mapping | `analysis/real_yeast/` | **fail** (confirm half) | H1 transfer **invalid** under the frozen rule, and it leaned the wrong way (rank-biserial −0.04). The Watcher cost on measured growth rate (YC) **fails** (p = 0.26) |
| *E. coli* CRISPRi titration of about 90 essential genes, glucose and glycerol (Mathis et al. 2021), partial capacity loss | `analysis/real_crispri/` | pass | **F1 passes** (failure response): the same partial knockdown costs less growth where demand is lower (glycerol), 25 of 37 held-out genes, sign p = 0.024, median +0.045. The dev half leaned the same way (p = 0.13). Close to bacterial growth laws |
| *E. coli* and *B. subtilis* mismatch-CRISPRi of about 250 essential genes each (Hawkins et al. 2020), shape and timing of the response | `analysis/real_crispri_hawkins/` | pass, pass | **Threshold shape splits**: "flat, then drop" **fails** in *E. coli* (24 of 86 genes; 73% near linear) and **passes** in *B. subtilis* (81 of 120, p = 8e-5). **Delayed onset passes** (K2): a knockdown costs more after the first 10 doublings than during them (p = 8e-28), but dCas9 build-up after induction predicts the same direction, so this is consistent with the buffer reading, not evidence for it. The authors' text already described the shapes |
| *E. coli* Keio collection, measured growth rate of about 3,900 single-gene deletions in LB and M63 (Lao and Ying 2026), cost of capacities a medium does not need | `analysis/real_keio_growth/` | pass | **Cost fails again.** Amino-acid biosynthesis deletions grow much slower in M63, where the capacity is needed (p = 3e-15), but not faster in LB, where it is not (p = 0.45). Motility deletions grow slightly faster in LB (p = 0.056 in confirm, 0.010 in dev; not significant as pre-registered); regulator and cell-wall deletions show no gain. The data fit a cell that switches unneeded capacities off, not fixed upkeep |
| *Acinetobacter baylyi* knockouts of about 520 essential genes followed 2-16 h (Gallagher et al. 2020), time to death after a capacity is lost | `analysis/real_depletion_speed/` | n/a | **Splits.** Envelope (Skin) knockouts die later than other essential knockouts, as the model's failure-response table predicts (4.96 vs 4.13 h, p = 4e-5, both halves and trials). The model's order Watcher before Skin is **reversed**: regulator knockouts die later (6.18 h, p = 0.98). Brake, Memory and Spotlight have no essential-gene counterpart, so the claim that Brake loss kills fastest is untested |

Net, counting only tests whose sanity check passed: R3 passed in RCH2 but **failed its
pre-registered replication** in two further organisms. R1, which is close to known biology, passed in
two of three organisms. Every other prediction failed (banks 6, firms 2, and R2 in three curated
organisms). Of the original predictions, **none survives**: the Brake and stress-Watcher predictions, as
mapped here, are refuted in banks, firms and bacteria. One revised prediction, chosen after seeing four organisms,
**passed in 15 held-out bacteria**: the Watcher (regulation) is needed when the cell must switch mode (new carbon or
nitrogen source). The effect is small and close to known physiology, and it did not transfer to yeast (the yeast
test's sanity check failed, and H1 leaned the wrong way). Cost predictions fail under a weak knockout proxy in
bacteria, on measured growth rates in yeast, and on measured Keio growth rates in *E. coli* (deleting a capacity the
medium does not need gives no gain). A post hoc revision ("a capacity costs only while forced on": repressor deletions should grow slower) also fails (`analysis/real_keio_repressor/`). One failure-response prediction passed: partial loss of an essential
function costs less growth where demand is lower (E. coli CRISPRi, modest effect, close to growth laws). The predicted threshold shape held in *B. subtilis* but not *E. coli*, and delayed onset after loss held but has a simpler explanation. On measured time to death after a gene knockout (*A. baylyi*), the barrier (Skin) fails late as predicted, but the predicted Watcher-before-Skin order is reversed. So the theory predicts
one capacity-condition pairing in bacteria, and **not** in general which capacities real systems need, at what cost. Data: FDIC data and
the firm CSVs are included (`data/SHA256SUMS`). The Fitness Browser database (`feba.db`, figshare
34741677, CC BY 4.0, about 10 GB) is not included; see `analysis/real_ecoli/DATA.md`. The yeast data (CC BY 4.0, about 3 MB) and the CRISPRi tables (CC BY 4.0, about 1.7 MB) are included in `analysis/real_yeast/data/` and `analysis/real_crispri/data/`. The Keio growth parameters (Lao and Ying 2026, CC BY 4.0) and UniProt keyword lists (CC BY 4.0) are included in `analysis/real_keio_growth/data/`. The Hawkins et al. 2020 tables have no open licence and are not included; `analysis/real_crispri_hawkins/fetch_data.sh` downloads them and checks their hashes. The same holds for Gallagher et al. 2020 Dataset S1 (`analysis/real_depletion_speed/fetch_data.sh`).

## Choosing a difference test

The four two-sample rules for a [0,1] outcome make different trade-offs. All four have a proved
false-rejection bound under independent draws with a common mean.

| Rule | Theorem | Best when |
|---|---|---|
| Hoeffding on p̂₁ − p̂₂ | `DiffContrast.diff_tail` | p near 1/2; any dependence between the two samples allowed |
| KL interval overlap | `BernKL.kl_two_sample_bern` | rare outcomes; any dependence between the two samples allowed |
| Direct Bernoulli-mgf difference | `BennettDiff.bern_diff_two_sample` | most cases (variance q(1−q)); needs all draws jointly independent |
| Random counts | `BennettRandom.bern_diff_random_alpha`, `BernKL.kl_two_sample_bern_random_alpha`, `RandomCount.random_diff_alpha` | visit counts not fixed in advance; all pay a union bound over counts and are conservative |

A simulation on known Markov chains (private working folder, exploratory, not part of this
repository) found the direct Bernoulli-mgf test the most powerful of these in every scenario tried.
That result is about the simulated chains, not about any real system.

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean 4.35.0) and Mathlib
(`v4.35.0`) are pinned in `lean-toolchain` and `lakefile.toml`.

```
lake exe cache get      # prebuilt Mathlib
lake build              # builds every module (OpenWorldRecursiveViability.lean imports them all)
scripts/audit.sh        # rebuilds and regenerates AXIOM_AUDIT.txt
```

The audit in this repository was produced by compiling each file with Lean 4.35.0 against
Mathlib v4.35.0. The 2026-11-29 audit was compiled against the same Mathlib, Aesop and Batteries
revisions as `lake-manifest.json` (Mathlib 56a0058), using a separate local build of those packages.
It was then recompiled inside this repository's own `.lake` tree, and the axiom report was identical line
for line (900 statements, 0 `sorryAx`). `OpenWorldViability.lean` (20 statements) was added afterwards and the
report regenerated in this repository's `.lake` tree (920 statements, 0 `sorryAx`; the earlier 900 lines unchanged). Six
further modules (`KernelBridges`, `CapacityCost`, `EdgeCapacity`, `ProbSandwich`, `HazardMixture`,
`IdentifyValue`; 43 statements) were added on 2026-11-30. The report was regenerated the same way (963
statements, 0 `sorryAx`; the earlier 920 lines unchanged). `LearnCost` (9 statements) was added the same day and
the report regenerated the same way (972 statements, 0 `sorryAx`; the earlier 963 lines unchanged). Eighteen further modules
(listed above, from `EdgeSlack` to `BarrierPricing`; 116 statements) were added on 2026-12-01 and the report
regenerated the same way (1088 statements, 0 `sorryAx`). `LearnCost.match_threshold_edge`, `ClimbKernel` and
`OverAdaptation` (21 statements) were added later the same day (1109 statements, 0 `sorryAx`). Fifteen further
modules (`InducibleCapacity`, `MurrayLaw`, `MurrayGeneral`, `SurvivalSelection`, `TuringInstability`,
`GoldenEdge`, `Stacking`, `StackClosure`, `Nesting`, `ReflexiveFive`, `LearnOnce`, `Theatre`, `Gradient`,
`WatcherKL`, `MaxSpend`; 158 statements) were added on 2026-12-02 and the report regenerated the same way
(1267 statements, 0 `sorryAx`). `NoisyProbeBound` moved to its own namespace `OWRV.NoisyProbeBound`, so its
three audit lines changed name only. Later the same day `WatcherTest` (16 statements) and
`GoldenEdge.kEdge_three_cubic` were added and `Memory`/`MemoryViability` moved into `Core/` without renaming
(1284 statements, 0 `sorryAx`; the earlier 1267 lines unchanged). Then `WatcherSequential` (7 statements) was
added (1291 statements, 0 `sorryAx`; the earlier 1284 lines unchanged). Then 10 statements showing the
sequential recursions equal the explicit product-measure sums were added (1301 statements, 0 `sorryAx`; the
earlier 1291 lines unchanged). On 2026-12-03, 28 modules (158 statements) were added: finite entropy and the
noisy-probing weak converse, shift annihilators and the controller-form internal model principle, reserve shift,
linear stability, volume contraction (linear, Jacobian, and Liouville `det (exp A) = exp (trace A)`), growth
rate, bifurcations, Hopf normal form, Kuramoto (two, N, locking existence), slow–fast tracking (discrete and
continuous), power laws, phyllotaxis, golden-ratio approximation, its sharpness and Hurwitz's theorem, entropy
production, autocatalytic sets, division area, free energy, and partial positive-slack results (`SlackHover`)
(1459 statements, 0 `sorryAx`; the earlier 1301 lines unchanged). Later on 2026-12-03, `SlackKernel` added
the exact positive-slack kernel without decay as a finite-horizon kernel, and `SlackDecay` the same with decay
(1470 statements, 0 `sorryAx`; the earlier 1459 lines unchanged). Then `SlackFormula` added the closed
formula without decay, `DriftSigns` the case `d < 0`, and `DecayGreedy` the counterexample showing greedy is
not optimal with decay (1489 statements, 0 `sorryAx`; the earlier 1470 lines unchanged). On 2026-12-04,
`DecayValue` closed the decay case exactly (explicit optimal plans with dual certificates, `decay_exact`) and
`RequisiteThresholds` added per-capacity necessity thresholds and the no-single-cut-off theorem (1523
statements, 0 `sorryAx`; the earlier 1489 lines unchanged). Later on 2026-12-04, `UpkeepKernel` gave the
upkeep kernel exactly for free buying or covered capacity and bracketed it otherwise, `UpkeepFormula` closed
affine upkeep without decay, and `NoveltyTransition` characterised transitions after a demand jump for a given
detection delay (1562 statements, 0 `sorryAx`; the earlier 1523 lines unchanged). Then `DetectSurvive`,
`ExpTail`, `ChangePoint` and `MultiChange` joined detection and survival in one probability bound: Markov and
exponential tails, a CUSUM change-point version, and several changes (1602 statements, 0 `sorryAx`; the
earlier 1562 lines unchanged). `AgentChain` then carried one agent's state through all changes (pre-change
evolution, adaptation from the alarm state, no reset between epochs) under an invariant-set certificate, set the
threshold from a known horizon bound, and fixed the README's Wald entry (1613 statements, 0 `sorryAx`; the
earlier 1602 lines unchanged). `DetectNecessary` built a case where detection is required: without buying
capacity every policy fails, the alarm deadline is exact (`μ + (n+1)γ ≤ X`), and a chain of purchases paid from
saved reserve meets a time-varying certificate, checked satisfiable in a concrete instance with upkeep (1635 statements, 0 `sorryAx`; the earlier 1613 lines unchanged).
A fourth review pointed out that `no_buy_fails` shows capacity must be bought, not that the change must be
detected. `ValueOfInfo` adds two worlds in which buying in advance is unaffordable in the quiet one, so no plan
fixed in advance survives both. `AnytimeDetect` gives an anytime false-alarm bound and a joint bound for
history-dependent observations, and `GrowState` covers a growing state space (product kernels, shared budget)
(1665 statements, 0 `sorryAx`; the earlier 1635 lines unchanged).
Then the three remaining gaps: `ValueOfInfo.policy_must_differ` shows that every policy (history-dependent,
reacting to error or reserve) that survives both worlds acts differently in them after the switch, with one
income rule for both worlds (`inst_policy`); `AnytimeChain` joins the anytime detector to a run of several
changes and to the agent's certificate (`chain_le`, `agent_chain`); `GrowState` adds interacting components
(`compose`, and an instance where interaction collapses the viable box to the origin: `strong_coupling`)
(1679 statements, 0 `sorryAx`; the earlier 1665 lines unchanged).
Then components added during the run: `GrowState.growSys` lets the environment append new components while
the agent runs (`grow_kern`, `grow_doomed`), and `paidSys` makes each one cost upkeep from a shared reserve and
interact with the others (`paid_viable`, `paid_doomed`; crowding instance `crowd_viable`, `crowd_doomed`)
(1690 statements, 0 `sorryAx`; the earlier 1679 lines unchanged).
Then the "still not covered" list and an integrated model: one rule works for unknown arrival sets and caps
(`paid_uniform`); the agent may decline and retire (`opt_viable`, `opt_doomed`); a hidden newcomer type can be
learned after one step (`learn_new`, `sign_learn`, `sign_blind`); `Integrated` gives one agent with dependent
observations, an anytime detector, capacity upkeep, sensing cost and growing components, with one failure bound
(`integrated_survival`), and an instance where fixed preparation and never switching both fail
(1712 statements, 0 `sorryAx`; the earlier 1690 lines unchanged).
Then the two gaps left by `Integrated`: `AdaptiveSense` lets the agent sense once every `q + 1` steps; a sensing
period is one `Integrated` step with rescaled parameters (`blk_eq`), so the same bound holds (`sense_survival`,
`between_safe`); sensing every step can drain the reserve (`dense_fails`) and sensing too rarely is fatal after
a rise (`sparse_fails`), with an instance where only the middle choice survives. For every switching rule that is
any function of the history, false switches plus missed switches have probability at least `ρ^(2n)/2`
(`test_lower`, `adaptive_lower`) (1730 statements, 0 `sorryAx`; the earlier 1712 lines unchanged).
Then `Domains`: with income linear in served demand, every budget condition of the integrated agent becomes an
explicit inequality in seven quantities (`lin_survival`), and one inequality, `g₀ + g₁ lo` against `κ hi + c m + σ`,
decides whether fixed preparation fails (`lin_fixed_fails`, `lin_adapt_needed`) or there is nothing to detect
(`lin_no_adapt_needed`) (1736 statements, 0 `sorryAx`; the earlier 1730 lines unchanged).
Then one integrated theorem instead of separate pieces: `Forever` lets windows and quiet lengths vary per change
and bounds total failure over infinitely many changes by `ε` (`agent_forever`, `windows_exist`), and
`IntegratedGrow` puts the growing, interacting, costly, capped components with hidden types into the agent's state,
together with periodic sensing and the reserve, under that bound (`unified`, `inst_forever`); the conditions are
each needed (`deficit_fails`, `sparse_fails`, `fixed_window_sum`) (1775 statements, 0 `sorryAx`; the earlier 1736
lines unchanged).
Then two modules addressing adaptive sensing and open-world uncertainty: `TwoStageSense` proves the randomized
adaptive sensing-and-switching lower bound (`rand_sense_lower`, `two_world_rand_max`), formalises observation-adaptive
two-stage sensing with an anytime supermartingale solvency bound (`solvency_anytime`, `two_stage_world1`), and proves
a strict separation beating every fixed sensing period (`adaptive_beats_all_fixed`); `OpenWorldUnified` adds a
mixture Shiryaev–Roberts detector for unknown post-change laws (`mix_fa_anytime`, `mix_bad_anytime`,
`mix_agent_forever`), multi-step observation-inferred hidden newcomer types (`belief_ok`, `multistep_beats_onestep`),
an adaptive state-reacting arrival adversary, and component retirement (`retire_necessary`) in one unified
indefinite-viability theorem (`unified_open_world`, `inst_open_world`, `inst_open_world_satisfiable`) (1832
statements, 0 `sorryAx`; the earlier 1775 lines unchanged).
On 2026-12-06, 14 further modules (207 statements) closed the remaining theoretical items across Open Questions 1, 4, 5, 6, 7 and 8 and lifted finite-prefix risk bounds to a genuine infinite-horizon probability space: `AdaptiveForever` (anytime two-stage sensing with unaligned changes across indefinitely many changes), `CompositeNoisy` (general Chernoff exponents `s ∈ (0, 1)`, uncountable pre-change dominating envelopes `μ ≤ q`, and noisy stochastic hidden-type inference), `ChernoffLower` (tight Chernoff–Stein converse for batch and arbitrary randomized sequential stopping rules), `AdaptiveIdentify` (optional-stopping Bayesian identification and uncountable `[0, 1]` impossibility / `ε`-net identification), `UpkeepConvexFormula` (exact greedy viability kernel for arbitrary convex non-decreasing upkeep at `η = 0`, plus counterexamples for concave upkeep and convex upkeep with decay), `GrandUnified` (multi-attempt patrol confirmation + Stage-2 Envelope-Mixture-SR and endogenous optimal cap/period design), `InfiniteSurvival` (Ionescu–Tulcea probability measure `trajLaw` on `ℕ → Ω` and the limiting theorem `exists_policy_forall_env_infinite_survival`), `BrakeDelayDiverge` (explicit divergence from impulse, basis and constant starts for all `d ≥ 1, k > kEdge d`), `McMillan` (Karush–McMillan inequality for uniquely decodable codes), `NoisyCapacityGeneral` (non-uniform prior Fano converse and BSC random-coding achievability), `StochasticLimits` (exact `TwoSpeed` EMA stationary variance and `GrowthValue` weak LLN), `WaldUnbounded` (measure-theoretic unbounded Wald's identity and unbounded sequential Watcher limits), `InternalModelFeedback` (closed-loop Francis–Wonham necessity and constructive robust tracking), and `ClassicalKernelBridges` (2×2 and 3×3 Routh–Hurwitz criteria plus direct `Kern` bridges for seven classical systems) (2039 statements, 0 `sorryAx`; the earlier 1832 lines unchanged).
On 2026-12-08, `InfiniteSurvivalSharp` (18 statements) upgraded the infinite-horizon theorem to a fully history-reactive post-change adversary, added a concrete non-vacuous instance, and sharpened the failure boundaries (vanishing separation, countable `Θ = ℕ` priors, reserve and jump shortfalls, finite binning on `ℕ`) (2057 statements, 0 `sorryAx`; the earlier 2039 lines unchanged). Then 47 modules ported from `google-deepmind/formal-papers` (`PaperLib`) and `TauCetiProject/TauCeti` under Apache-2.0, plus four OWRV bridge modules, were added: the 1,369 ported statements cover measure-theoretic martingales and path laws, Ville/e-process sequential statistics and change-point detection, viability and control-barrier theory, Fenichel slow-manifold theory, Kuramoto continuum locking, and finite Markov-game/Blackwell-optimality theory; the 47 bridge statements connect those results to the `OWRV.*` viability kernels, classical systems, infinite-survival agent, and Markov-game viability world (3473 statements, 0 `sorryAx`; the earlier 2057 lines unchanged). Attribution and the exact source mapping for every ported file are in `THIRD_PARTY_NOTICES.md`.

55 later original entries bring the present total to 3,528.

Experiments:

```
sh analysis/reproduce.sh        # every frozen pre-registration and data hash, plus self-tests (about a minute)
sh analysis/reproduce.sh real   # also re-runs the six real-system tests whose data are included and checks
                                # each output is byte-identical to the committed one (a few minutes)
sh analysis/reproduce.sh full   # also re-runs the simulation confirms (about 26 h)
```

Data without an open licence (Hawkins et al. 2020, Gallagher et al. 2020, the Fitness Browser database) are
fetched by each test's `fetch_data.sh` and are reported as "not present" until fetched.
`.github/workflows/ci.yml` runs the Lean build, compares a fresh axiom audit with `AXIOM_AUDIT.txt`, and runs
`reproduce.sh real` on every push.

## License

MIT (see `LICENSE`).
