/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.ROIE.EndogenousModelSystem
import OpenWorldRecursiveViability.Core.GenerativeSelf

/-!
# Safety transfer for a revised executable theory

This bridge reuses `GenerativeSelf.sim_sound`. A versioned theory is interpreted as a closed-loop
viability system: its own recognition rules and policy choose actions, and its own observation and
interpretation functions update the claim/evidence state. A candidate revision can certify safety
in a target system only when its safe set is conservative and its transitions cover every target
successor. Approval by itself is not such a certificate.
-/

namespace OWRV.ROIE

open OWRV.RecursiveViability

universe u

/-- The physical state, current claim, and current evidence used by the active executable theory. -/
abbrev ExecutableTheoryState (World Resource Claim Evidence : Type u) :=
  (World × Resource) × (Claim × Evidence)

/-- Run one executable theory's own policy, dynamics, observation, and evidence interpretation. -/
def executableTheoryTransition
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance : Type u}
    (theory : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance)
    (state : ExecutableTheoryState World Resource Claim Evidence) (disturbance : Disturbance) :
    ExecutableTheoryState World Resource Claim Evidence :=
  let material := state.1.1
  let resources := state.1.2
  let claim := state.2.1
  let evidence := state.2.2
  let statuses := theoryStatuses theory claim evidence
  let action := theory.chooseAction material resources claim evidence statuses
  let result := theory.evolve material resources action disturbance
  let observation := theory.observe result.1 result.2
  let evidence' := theory.interpret observation
  let claim' := theory.updateClaim claim evidence'
  ((result.1, result.2), (claim', evidence'))

/-- Closed-loop safety system induced by one executable theory. Its only controller action is the
theory's own policy, so viability here evaluates the deployed policy and model together. -/
def executableTheorySystem
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance : Type u}
    (theory : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance)
    (admissible : ExecutableTheoryState World Resource Claim Evidence → Set Disturbance)
    (safe : Set (ExecutableTheoryState World Resource Claim Evidence)) :
    Sys (ExecutableTheoryState World Resource Claim Evidence) Unit Disturbance where
  F := fun state _ disturbance => executableTheoryTransition theory state disturbance
  adm := admissible
  K := safe

/-- If a candidate theory's safe set is contained in the target safe set and its closed-loop model
can match every target successor, viability under the candidate implies viability in the target. -/
theorem executableTheory_kernel_transfers
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance : Type u}
    (candidate target : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance)
    (candidateAdmissible targetAdmissible :
      ExecutableTheoryState World Resource Claim Evidence → Set Disturbance)
    (candidateSafe targetSafe : Set (ExecutableTheoryState World Resource Claim Evidence))
    (hSafe : candidateSafe ⊆ targetSafe)
    (hSuccessors : ∀ state (_action : Unit), ∀ disturbance ∈ targetAdmissible state,
      ∃ candidateDisturbance ∈ candidateAdmissible state,
        executableTheoryTransition candidate state candidateDisturbance =
          executableTheoryTransition target state disturbance) :
    Kern (executableTheorySystem candidate candidateAdmissible candidateSafe) ⊆
      Kern (executableTheorySystem target targetAdmissible targetSafe) := by
  exact OWRV.GenerativeSelf.sim_sound
    (executableTheorySystem candidate candidateAdmissible candidateSafe)
    (executableTheorySystem target targetAdmissible targetSafe) hSafe hSuccessors

/-- An approved model replacement is safe in the target whenever the proposal has a simulation
certificate of the form required above. Governance approval alone is insufficient. -/
theorem approved_revision_kernel_transfers
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (mechanism : ModelRevisionMechanism World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (stepDisturbance : Disturbance)
    (target : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance)
    (candidateAdmissible targetAdmissible :
      ExecutableTheoryState World Resource Claim Evidence → Set Disturbance)
    (candidateSafe targetSafe : Set (ExecutableTheoryState World Resource Claim Evidence))
    (hApproved : theoryRevisionDecision mechanism state stepDisturbance = .approved)
    (hSafe : candidateSafe ⊆ targetSafe)
    (hSuccessors : ∀ modelState (_action : Unit), ∀ disturbance ∈ targetAdmissible modelState,
      ∃ candidateDisturbance ∈ candidateAdmissible modelState,
        executableTheoryTransition (proposedTheory mechanism state stepDisturbance)
            modelState candidateDisturbance =
          executableTheoryTransition target modelState disturbance) :
    Kern (executableTheorySystem (selfModelStep mechanism state stepDisturbance).activeTheory
      candidateAdmissible candidateSafe) ⊆
      Kern (executableTheorySystem target targetAdmissible targetSafe) := by
  rw [selfModelStep_installs_approved_theory mechanism state stepDisturbance hApproved]
  exact executableTheory_kernel_transfers
    (proposedTheory mechanism state stepDisturbance) target
    candidateAdmissible targetAdmissible candidateSafe targetSafe hSafe hSuccessors

/-! ## Candidate model against the actual environment

The preceding bridge compares two executable theories. The following version makes the target
explicitly physical: the candidate still supplies the policy, but the environment supplies actual
state evolution and observations. The transition-coverage premise is therefore the certificate
that connects model predictions to the real plant.
-/

/-- Deploy a theory's policy and evidence interpretation while taking physical evolution and
observation from the actual environment. -/
def deployedActualTransition
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance : Type u}
    (theory : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance)
    (environment : PhysicalEnvironment World Resource Observation Action Disturbance)
    (state : ExecutableTheoryState World Resource Claim Evidence) (disturbance : Disturbance) :
    ExecutableTheoryState World Resource Claim Evidence :=
  let material := state.1.1
  let resources := state.1.2
  let claim := state.2.1
  let evidence := state.2.2
  let action := theory.chooseAction material resources claim evidence
    (theoryStatuses theory claim evidence)
  let result := environment.evolve material resources action disturbance
  let observation := environment.observe result.1 result.2
  let evidence' := theory.interpret observation
  let claim' := theory.updateClaim claim evidence'
  ((result.1, result.2), (claim', evidence'))

/-- The deployed policy evaluated against the physical environment and its safety constraints. -/
def deployedActualSystem
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance : Type u}
    (theory : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance)
    (environment : PhysicalEnvironment World Resource Observation Action Disturbance) :
    Sys (ExecutableTheoryState World Resource Claim Evidence) Unit Disturbance where
  F := fun state _ disturbance => deployedActualTransition theory environment state disturbance
  adm := fun state => environment.admissible (state.1.1, state.1.2)
  K := {state | environment.safe state.1.1 state.1.2}

/-- Model viability transfers to the actual environment only with both a conservative safety set
and successor coverage for every disturbance the actual environment permits. -/
theorem model_kernel_transfers_to_actual_environment
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance : Type u}
    (candidate : ExecutableTheory World Resource Observation Evidence Claim Institution Entity Category Attribute Action Disturbance)
    (environment : PhysicalEnvironment World Resource Observation Action Disturbance)
    (candidateAdmissible : ExecutableTheoryState World Resource Claim Evidence → Set Disturbance)
    (candidateSafe : Set (ExecutableTheoryState World Resource Claim Evidence))
    (hSafe : candidateSafe ⊆ (deployedActualSystem candidate environment).K)
    (hSuccessors : ∀ state (_action : Unit), ∀ disturbance ∈ (deployedActualSystem candidate environment).adm state,
      ∃ candidateDisturbance ∈ candidateAdmissible state,
        executableTheoryTransition candidate state candidateDisturbance =
          deployedActualTransition candidate environment state disturbance) :
    Kern (executableTheorySystem candidate candidateAdmissible candidateSafe) ⊆
      Kern (deployedActualSystem candidate environment) := by
  exact OWRV.GenerativeSelf.sim_sound
    (executableTheorySystem candidate candidateAdmissible candidateSafe)
    (deployedActualSystem candidate environment) hSafe hSuccessors

/-- After an endogenous revision is approved, the newly active candidate transfers model
viability to the physical environment if that candidate has a safety and successor-coverage
certificate. The theorem concerns the installed model at the next decision point; it does not
assert that revision approval itself supplies the certificate. -/
theorem approved_endogenous_revision_kernel_transfers
    {World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance : Type u}
    (mechanism : EndogenousRevisionMechanism World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (environment : PhysicalEnvironment World Resource Observation Action Disturbance)
    (state : SelfModelState World Resource Observation Evidence Claim Institution Entity Category Attribute Governance Action Disturbance)
    (stepDisturbance : Disturbance)
    (candidateAdmissible : ExecutableTheoryState World Resource Claim Evidence → Set Disturbance)
    (candidateSafe : Set (ExecutableTheoryState World Resource Claim Evidence))
    (hApproved : endogenousDecision mechanism environment state stepDisturbance = .approved)
    (hSafe : candidateSafe ⊆ (deployedActualSystem
      (endogenousProposal mechanism environment state stepDisturbance) environment).K)
    (hSuccessors : ∀ modelState (_action : Unit),
      ∀ disturbance ∈ (deployedActualSystem
        (endogenousProposal mechanism environment state stepDisturbance) environment).adm modelState,
        ∃ candidateDisturbance ∈ candidateAdmissible modelState,
          executableTheoryTransition
              (endogenousProposal mechanism environment state stepDisturbance)
              modelState candidateDisturbance =
            deployedActualTransition
              (endogenousProposal mechanism environment state stepDisturbance)
              environment modelState disturbance) :
    Kern (executableTheorySystem
      (endogenousProposal mechanism environment state stepDisturbance)
      candidateAdmissible candidateSafe) ⊆
      Kern (deployedActualSystem
        (endogenousStep mechanism environment state stepDisturbance).activeTheory environment) := by
  rw [endogenousStep_installs_approved_model mechanism environment state stepDisturbance hApproved]
  exact model_kernel_transfers_to_actual_environment
    (endogenousProposal mechanism environment state stepDisturbance) environment
    candidateAdmissible candidateSafe hSafe hSuccessors

end OWRV.ROIE
