# Reflexive Ontology and Institutional Evolution

**Status:** foundational architecture draft, 18 December 2026. The associated Lean module is
`OpenWorldRecursiveViability/ROIE/Foundation.lean`. This document defines a research architecture;
it is not a theorem about how any real institution behaves.

## Central thesis

An economy is not only a system society operates; it is also a system through which society
determines what counts as an asset, owner, transaction, claim, productive resource, or eligible
participant. Those definitions affect what can be financed, exchanged, insured, or governed. The
resulting actions change material conditions and produce new evidence, relationships, and
classification problems. Society therefore allocates wealth while also producing and revising some
of the categories through which wealth and rights become institutionally actionable.

This is not a claim that society creates material truth by declaration. A physical entity and its
condition constrain descriptions of it. Institutional recognition nevertheless affects the actions
available to people and organizations, and those actions can change the material world that later
institutions encounter.

The framework is named **Reflexive Ontology and Institutional Evolution (ROIE)**. It is a
methodological foundation for the programme's domain theories, rather than another domain-specific
subsystem.

## From wealth distribution to economic possibility

The research began with productive wealth: who produces it, owns it, finances it, receives its
returns, and governs its distribution. ROIE adds an earlier institutional question: how do claims
become recognizable as ownership, collateral, income, liability, or eligibility in the first place?
This step is analytically distinct from allocation, although categories and distributions evolve
together over time.

Consider one farmer's cattle. The same animals have persistent material identities and biological
conditions, while different institutions form different representations. A veterinarian records
health and vaccination; a farmer tracks feed costs, milk, labour, and offspring; a bank assesses
ownership, collateral value, and enforceability; an insurer classifies mortality risk; a regulator
applies registration and safety rules. Each representation serves a purpose and omits information.
The bank's collateral category cannot substitute for the animal's health, and the animal's
productivity alone does not guarantee that a bank will finance it.

The institutional path can be represented as:

\[
\text{material entity and condition}
\to \text{observation and evidence}
\to \text{classification}
\to \text{recognition}
\to \text{economic action}
\to \text{changed material conditions and new evidence}.
\]

This path is a model architecture, not a claim that every decision follows a single sequence.
Recognition can shape access to finance and investment; investment can change productivity,
infrastructure, and record quality; these changes can influence later assessments. A cycle of
non-recognition and underinvestment, or recognition and expanding investment, is a causal hypothesis
to test. Neither direction is inevitable, and material, legal, political, and market conditions may
also drive the outcome.

## Architecture: distinct layers with explicit links

| Layer | Formal object | Main question |
| --- | --- | --- |
| Material world | Entities, identity, relations, and changing conditions | What exists, and what is its actual condition? |
| Observation | Measurements produced by instruments and observers | What was observed, when, and by whom? |
| Evidence | Claims, support relations, provenance, and integrity | What does the record support, and is the record intact? |
| Plural ontology | Institution- and purpose-specific, versioned categories and attributes | How does a given institution represent an entity? |
| Recognition | Versioned rules that map claims and evidence to statuses | Which claims or rights does the institution recognize? |
| Economic action | Contracts, finance, production, exchange, and allocation | What actions become available or restricted? |
| Ontology governance | Proposals, authority, contestation, review, and revision | Who can change a category, rule, or translation? |
| Reflexive evolution | State transitions caused by actions and new observations | How do present classifications and actions change future conditions and concepts? |

The intended feedback is not a one-way pipeline. In abbreviated form:

\[
W_t \longrightarrow E_t \longrightarrow O_t \longrightarrow R_t \longrightarrow A_t
\longrightarrow W_{t+1}, \qquad
O_{t+1}=\operatorname{Revise}(O_t,E_{\le t+1},G_t).
\]

Here `W` is the material and institutional world, `E` is evidence, `O` is a particular ontology
version, `R` is an explicit recognition rule, `A` is an action, and `G` is the governance of
revision. The arrows are relations to model and test, not automatic implications. Economic activity,
classification, and distributions may co-evolve.

## Four validity questions

For each claim, keep four questions distinct:

1. **Material validity:** does the claim match the entity and its actual condition?
2. **Epistemic validity:** is there reliable evidence that supports the claim?
3. **Institutional validity:** does the applicable rule recognize the claim?
4. **Normative legitimacy:** is applying that rule justified under an explicit standard?

Evidence integrity is an additional property of the record. An intact record can support a false
claim; a true claim can lack adequate evidence; a well-supported claim can fail an institution's
rule; and a rule can be followed without being legitimate. A formal model may connect these
questions only through stated assumptions or proved bridges.

This prevents both errors at once: treating institutional declaration as unrestricted material
truth, and treating institutional categories as causally irrelevant labels.

## Plural, versioned representations

An entity keeps a material identity while its condition, ownership relationships, and institutional
status can change. The same entity may have simultaneous representations under a bank's, a
veterinarian's, a farmer's, and an insurer's ontology. Each representation has an institution,
purpose, and semantic version. No representation is made authoritative merely because its
institution has more power.

Translations between ontology versions are explicit relations, not presumed equivalences. A
translation can be partial, many-to-many, context-dependent, or disputed. Each applied translation
should carry an information-loss record, including unmapped categories, merged distinctions, and
attributes omitted for the target use. Meaning preservation must be proved for a stated purpose; it
is never inferred from internal consistency or successful data conversion alone.

## Ontological power and material limits

Ontological power is the authority to create or select institutional categories, set evidential
requirements, define which relations create rights, approve translations, accept revisions, and
decide who may challenge them. It changes institutional legibility and the distribution of
opportunities. It does not determine material truth: recognizing an animal as collateral cannot
make it healthy, and recognizing a title cannot remove physical constraints on land.

The causal loops from recognition to finance, investment, infrastructure, evidence, and later
recognition are hypotheses. Exclusion may reproduce itself; recognition may enable investment and
new evidence. Neither loop should be presented as inevitable without data and a causal design.

This broadens the political-economy account of power. Control over wealth, lending, or information
matters; so does authority over the categories that determine which evidence counts, which claims
create rights, and who can challenge a classification. That authority affects institutional
legibility, not unrestricted material truth.

## Jointly changing states and meanings

The recursion must not quietly vary one component while treating every other component as fixed.
Material condition, resources, evidence, claims, ontology, the active model, and governance belong
to one joint configuration. Meaning and recognition are evaluated against that whole configuration;
the model selects an action from it; and prediction and actual evolution each return a complete
candidate next configuration:

\[
\begin{aligned}
m_t(c) &= \mu(C_t,c), \\
r_t &= \rho(C_t), \\
a_t &= \pi(C_t), \\
\widehat C_{t+1} &= \operatorname{Predict}(C_t,a_t,\xi_{t+1}), \\
C^{\mathrm{actual}}_{t+1} &= \operatorname{Realize}(C_t,a_t,\xi_{t+1}), \\
C_{t+1} &= \operatorname{Revise}(C_t,\widehat C_{t+1},C^{\mathrm{actual}}_{t+1}).
\end{aligned}
\]

Here `Cₜ` contains all changing material and institutional variables, including the active ontology,
model, and governance. Thus a concept's meaning can change when the joint configuration changes;
recognition can affect actions; and actions can change the next material, evidential, and
institutional configuration. The update returns the whole next state rather than updating one
coordinate under a built-in assumption that the others stay constant.

`ROIE.JointStateRecursion` formalizes this interface and connects it to the existing viability
kernel. The earlier `EndogenousModelSystem` is a more factorized special case: its physical plant is
parameterized over material condition and resources, while the internal model and governance sit in
the recursive state. The joint model permits feedback through the complete configuration.

`ROIE.ReflexiveOntologyMachine` makes the target object explicit. Its state contains the active
ontology and model code. Meaning, recognition, action, and prediction are interpreted using that
current code and the complete joint state. The system predicts a whole next state, the actual
environment realizes a whole next state, and revision receives both before installing a revised
ontology and model. The actual material and resource outcome is carried forward from realization,
so a semantic update does not rewrite what physically occurred. The state transition is recursive,
and the generic viability theorem applies to it.

`ROIE.ReflexiveOntologyMachineExample` instantiates the machine with a finite toy case. A mismatch
between a one-unit prediction and a two-unit realized change revises both the model code and ontology
version. That revision changes the meaning and institutional recognition of a claim, changes the
next action, and makes the revised model's next prediction agree with the realized outcome. Its
rules are stipulated to demonstrate the recursion, not fitted to empirical data. The example also
proves a finite invariant: its reserve starts at five, falls to four during the initial adaptation,
and then remains at four, so the stated reserve threshold holds forever in this toy system.

The interpreter and revision interface are still the Lean model's fixed metalevel. The current model
code and ontology can revise themselves within that interpreter. If revision governance must also
change endogenously, its code must join the state and be interpreted by a higher-level semantics.
Lean's kernel remains the external logic that checks the resulting statements.

## Carrying safety through repeated revisions

`ROIE.RevisionCertificates` gives each ontology and model pair its own safety certificate. The
environment first produces an outcome satisfying an arrival condition. A separate proof shows that
the revised ontology and model protect that realized outcome. The arrival condition can describe a
state that the old certificate no longer covers. The resulting invariant gives safety at every
horizon when the initial state is protected.

`ROIE.RevisionCertificatesExample` makes the changing requirement explicit. At version `m`, the
reserve must be at least `4 + m`. Each step adds one reserve unit and advances the ontology and model
versions by one. The trajectory has version `n + 1` and reserve `n + 5` after `n` steps. Lean proves
the certificate and the trajectory formula for every `n`. The example assumes that income and the
revision rule continue as specified.

The type signature makes all current state available to every rule; a particular rule can still
ignore some components. Claims that a specific component causally changes another need an explicit
influence condition and, for real institutions, empirical support. Complete feedback is a modeling
capability here, not a finding that every variable always changes every other variable in every
period. The joint-state interface also needs a material-consistency condition in any concrete model:
an institutional revision may change recognition and future action, but must not rewrite the actual
material outcome that has already occurred.

## Formal invariants and their status

The Lean foundation begins in `ROIE.Foundation`, which introduces types for material claims and
states, evidence, versioned ontologies, representations, recognition rules, normative standards,
and ontology translations. `ROIE.ReflexiveDynamics` first put versioned institutional schemas
inside a system state while leaving the operating functions fixed. `ROIE.SelfModelRevision` then
puts the active executable model itself in the state, so a governed revision can replace its
ontology, recognition schemas, policy, interpretation functions, and predicted transition law.

There is a crucial modeling distinction: an internal model's predicted transition is not the same
thing as the actual world's transition. `ROIE.EndogenousModelSystem` makes that distinction
explicit. It stores the model in the evolving state, but takes actual physical evolution and
observation from a separate `PhysicalEnvironment`. The model chooses the action and predicts an
outcome; the environment produces the actual outcome; the actual observation is interpreted under
the current model; then the revision mechanism receives both the prediction and the realized
outcome. This is the version to use when talking about a system detecting that its map no longer
fits the territory. Earlier `SelfModelRevision` examples remain useful demonstrations of what
changing an executable model does, but by themselves they are model-internal examples, not a
validated world-model comparison.

Write the state as `Xₜ = (Wₜ, Bₜ, Yₜ, Eₜ, Cₜ, Mₜ, Gₜ)`: actual material condition `W`, resources
`B`, observation `Y`, evidence `E`, claim `C`, active executable model `M`, and revision governance
`G`. The model contains a versioned ontology and recognition schemas, plus functions for
interpreting evidence, updating claims, selecting actions, and predicting transitions. A separate
environment `P` determines actual evolution, observations, admissible disturbances, and material
safety. One step is:

```text
recognized statuses Rₜ = Mₜ.recognition(Cₜ, Eₜ)
action aₜ              = Mₜ.policy(Wₜ, Bₜ, Cₜ, Eₜ, Rₜ)
predicted outcome      = Mₜ.transition(Wₜ, Bₜ, aₜ, disturbanceₜ₊₁)
actual outcome         = P.transition(Wₜ, Bₜ, aₜ, disturbanceₜ₊₁)
observation Yₜ₊₁       = P.observe(actual outcome)
evidence Eₜ₊₁          = Mₜ.interpret(Yₜ₊₁)
candidate M̂ₜ₊₁        = propose(Xₜ, Yₜ₊₁, predicted outcome, actual outcome, Eₜ₊₁)
Mₜ₊₁                  = M̂ₜ₊₁ if governance approves; otherwise retain Mₜ
governance Gₜ₊₁       = update(Gₜ, revision decision)
```

Today's model interprets the situation and selects actions. Its transition law predicts what the
action will do; the physical environment determines what actually happens. The difference between
predicted and actual outcomes can inform a proposed revision. Approval changes the model used for
later decisions. This places the model itself inside the recursion while keeping actual material
conditions outside the model's power to declare. The proposal and approval procedure remains fixed
in this first version, so the meta-rules for changing models do not yet revise themselves.

The Lean results prove that (1) recognition rules stay aligned with ontology versions, (2) rejected,
contested, or deferred proposals leave the current schema or model package unchanged, (3) approval
installs the proposed schema or full executable model, (4) well-formed revisions preserve schema
coherence, and (5) later actions use the model currently stored in the state. A cattle-collateral
example demonstrates schema revision changing recognition, action, material condition, and a
reserve. A second toy example changes both the recognition rule and the transition function: after
approval the revised policy selects a different action, and the revised transition law produces a
different modeled outcome. `ROIE.EndogenousModelSystemExample` adds the explicit map-versus-territory
case: the initial model predicts `(1, 4)`, the physical environment produces `(2, 4)`, the
discrepancy triggers approval, and the revised model predicts the next actual step correctly. These
are stipulated finite examples, not fitted data or evidence that real systems revise accurately.

`ROIE.ViabilityBridge` reuses the pre-existing `GenerativeSelf.sim_sound` theorem. Its newer
actual-environment bridge evaluates the candidate's policy and evidence interpretation while the
physical environment supplies real evolution and observations. If (a) every state the candidate
calls safe is actually safe and (b) every successor the real environment permits is represented by
some candidate-model successor, then viability under the candidate transfers to the actual system.
An approved endogenous revision gets this guarantee only when that proposal satisfies the same
certificate. Approval alone does not establish safety or model coverage. For repeated revisions,
`EndogenousModelSystem` places the changing model inside the recursive state and proves that an
inductive invariant implies survival. The finite `ReflexiveOntologyMachineExample` constructs a
reserve invariant; finding one for a substantive application remains open.

`ROIE.JointStateRecursion` adds the coupled extension. Its state contains material condition,
resources, observation, evidence, claims, ontology, active model, and governance. Meaning,
recognition, and policy are functions of this entire state, and prediction, actual evolution, and
revision operate on full configurations. The generic viability theorem applies to this joint
recursion; the result is conditional on an invariant, which the module does not construct.

The ROIE-specific audit lists each foundation, dynamics, example, and bridge theorem with
`#print axioms`. Its current counts and axiom output are recorded in `outputs/roie_foundations/VERIFICATION.md`;
no listed declaration should report `sorryAx`. Transfer theorems inherit the standard
`[propext, Classical.choice, Quot.sound]` from the existing `sim_sound` result.

These examples are logical demonstrations only. Their evidence, approval rules, action rules, and
effects are stipulated to make the feedback visible; they are not estimates or facts about real
livestock markets, banks, firms, agencies, or farmers.

This is a model-revision architecture with a **conditional model-to-world viability-transfer
theorem** and a general invariant-to-survival result for the repeated process. It is not yet a
theorem that arbitrary evidence-driven revision preserves viability over an unbounded sequence. The
meta-level proposal and governance rules remain fixed; we have not proved they select accurate or
legitimate revisions, or that they automatically produce the safety and successor-coverage
certificate. We now have a discounted minimax resource policy for finite state/action/outcome
abstractions, but have not instantiated it for the real-valued integrated ship or exhibited a robust
invariant for a real application. Category and attribute carriers are fixed across
versions in this first slice; genuinely new categories require explicit ontology extension and
translation bridges.

`ROIE.Foundation` also includes logical countermodels for these non-implications:

* institutional recognition does not, by itself, imply material existence or condition;
* evidence integrity does not, by itself, imply truth;
* recognition does not, by itself, imply evidential support or productivity;
* productivity does not, by itself, imply financeability;
* recognition does not, by itself, imply normative legitimacy;
* internal consistency does not, by itself, imply representational adequacy; and
* a translation need not preserve classification.

These countermodels show what cannot be inferred from the bare schema. They are not empirical
counterexamples and do not say that the propositions are always unrelated. Particular theories may
prove bridges under explicit premises. The recognition predicate is defined as the output of a
specified recognition rule. Classification preservation is a separate property to prove for each
translation. The ROIE-specific audit covers the foundation, schema recursion, full self-model
revision, both toy examples, and the viability bridge. These declarations have not yet been added to
the repository-wide release audit or CI.

The following programme requirements are broader than these initial modules and remain to be formalized:

* explicit material identity and identity-preserving histories across changing representations;
* observation and evidence provenance, integrity, and support semantics;
* audited information loss for partial or many-to-many translations;
* governance rights and procedures for proposing, accepting, contesting, and appealing revisions;
* domain-grounded evidence provenance and revision procedures, including who can challenge or
  appeal model changes;
* an application-level repeated-revision invariant that establishes the simulation certificate at
  every step and connects model revision to long-run viability and objective achievement in a
  calibrated domain; and
* model adequacy as an empirical relationship to a target domain and intended use.

Normative legitimacy must use an explicit normative standard. Lean can prove what follows from that
standard; it cannot choose the standard or validate its social justification on its own.

## Reflexive role of formal methods

Lean checks whether a conclusion follows from a model's definitions and assumptions. It does not
show that those definitions adequately describe a target society. ROIE therefore treats semantic
versions, scope statements, translation bridges, and adequacy evidence as part of research
provenance. When an ontology changes, earlier proofs remain statements about their original
definitions. A separate bridge must show which conclusions survive the revision and what information
or distinctions are lost.

## Versioning and theorem portability

Every formal result that depends on a representation should identify its ontology version, recognition
rules, and assumptions. Revisions create a new version; they do not silently mutate the premises of
an old theorem. A bridge between versions must state which definitions, observations, and conclusions
are preserved, weakened, or lost. Theorems remain valid within their original definitions; portability
to a revised model is a separate theorem.

Internal consistency is necessary for a coherent formal model, but it is not evidence that the model
represents a target institution adequately. Representational adequacy requires measurement,
provenance, comparisons with the target, and scrutiny of omitted groups and consequences.

## Relationship to current programmes

| Programme | ROIE role |
| --- | --- |
| Lean economics and ESC Finance | Formalize how events and states become claims, rights, liabilities, and economic actions. |
| Political economy and power architecture | Study control over productive resources and authority over categories, evidence, and decisions. |
| Zero-knowledge and verifiable AI | Verify specified computations and provenance while preserving the distinction between verification and truth. |
| Cybernetics | Model feedback, observation, control, and revision as endogenous processes. |
| Control-society analysis | Study how classifications and continuous assessment modulate access and available actions; formal claims need explicit institutional models. |
| OWRV | Study viability under changing conditions; ROIE now models ontology/model revision and has a finite robust discounted-allocation bridge. Integration with the probabilistic infinite-survival theorem remains future work. |
| Empirical political economy | Test whether representations and recognition rules fit the people, institutions, and material processes they describe. |

Adjacent formal results already study model inadequacy and representation aliasing, especially in
`Dynamics/ModelRevision.lean`. ROIE should connect to those results with explicit bridges rather than
relabel them as institutional ontology theorems.

`Cybernetics/GenerativeSeed.lean` makes inheritance explicit: the current configuration and an
application-defined record of prior work/decisions form one state. The forecast excludes the actual
outcome; the transition compares model prediction with realization, updates the configuration and
inherited record, and preserves the realized material result. `Cybernetics/LongRunViablePolicy.lean`
then supplies the finite discounted bridge. It reuses the viability kernel and the discounted
minimax Bellman results to choose among actions that preserve the kernel.
The policy is optimal for the supplied worst-case discounted cost over the specified finite model,
even against history-dependent alternative policies, and stays within the modeled safe region for
every admissible outcome. For an economic return objective, define stage cost as negative reward.
The state must contain a sufficient summary of inherited conditions and decisions; if past actions,
pipeline versions, or records affect future transition or cost, omit them only after proving they are
irrelevant. The theorem still needs a finite abstraction, a nonempty admissible outcome at every
viable state, and a discount factor below one. It does not itself establish model adequacy or
empirical safety.

## Staged research plan

1. **Core vocabulary and logical boundaries:** stabilize the typed distinctions in `ROIE.Foundation`
   and add small countermodels for invalid inferences.
2. **Versioned institutional schemas:** add claims, rights, recognition rules, evidence provenance,
   and versioned mappings for a deliberately small domain.
3. **Translation and governance:** define mapping audits and decision rights for schema revision,
   appeal, and contestation.
4. **Extend the viability bridge across repeated revisions:** prove the proposal/governance process
   supplies safety and successor-coverage conditions at every step, then establish an invariant or
   infinite-horizon guarantee with resource constraints and maintenance.
5. **Bridges to existing theories:** connect ROIE to model revision, cross-scale adequacy, OWRV,
   ESC Finance, and power models while preserving each theorem's assumptions.
6. **Empirical validation:** select one institution and test material, epistemic, institutional, and
   legitimacy claims separately before using the model to motivate policy.

The programme's central question is: **How does society continuously construct, recognize, govern,
and transform the reality within which economic life takes place, and how is the power to do so
distributed?**

Its guiding normative question is: **How can society organize the production and transformation of
material wealth while keeping the authority to define categories, recognize claims, and shape future
opportunities contestable, accountable, and responsive to the world represented?**
