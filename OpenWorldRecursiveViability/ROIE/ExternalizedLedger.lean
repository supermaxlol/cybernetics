/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib.Logic.Function.Basic

/-!
# Externalized ledger as a versioned state-transition system

This module formalizes a narrow but reusable ledger layer: records bind claims
and relations to evidence, provenance, an authorizing authority, and the schema
version under which they were entered. Updates append to an audit history while
changing a separate current view. A schema revision advances the active version
without deleting old evidence; entries from earlier versions cease to count as
currently recognized until reconsidered.

The model does not establish that a ledger is materially true, normatively
legitimate, or economically productive. Those are distinct obligations for an
application. Nor does it prove that more stored information creates power.
-/

namespace OWRV.ExternalizedLedger

universe u

inductive RecognitionStatus where
  | recognized
  | rejected
  | contested
  | revoked
  deriving DecidableEq, Repr

/-- A record links an entity and relation to a value, evidence, provenance,
authorizing actor, and the ontology version used to interpret it. -/
structure ClaimRecord
    (ClaimId Entity Relation Value Evidence Provenance Authority : Type u) where
  claimId : ClaimId
  subject : Entity
  relation : Relation
  value : Value
  evidence : Evidence
  provenance : Provenance
  authorizedBy : Authority
  ontologyVersion : Nat
  status : RecognitionStatus

/-- Audit events preserve both claim updates and schema changes. -/
inductive Event
    (ClaimId Entity Relation Value Evidence Provenance Authority : Type u) where
  | claimRecorded : ClaimRecord ClaimId Entity Relation Value Evidence Provenance Authority →
      Event ClaimId Entity Relation Value Evidence Provenance Authority
  | schemaRevised : Nat → Nat → Authority →
      Event ClaimId Entity Relation Value Evidence Provenance Authority

/-- Append-only history plus an authoritative current view. The current view
can change, but the event history remains available for audit. -/
structure Ledger
    (ClaimId Entity Relation Value Evidence Provenance Authority : Type u) where
  schemaVersion : Nat
  history : List (Event ClaimId Entity Relation Value Evidence Provenance Authority)
  current : ClaimId → Option
    (ClaimRecord ClaimId Entity Relation Value Evidence Provenance Authority)

/-- Governance supplies separate permissions for changing claim status and
advancing the ontology/schema version. -/
structure AuthorityRules
    (ClaimId Evidence Authority : Type u) where
  mayRecord : Authority → ClaimId → Evidence → RecognitionStatus → Prop
  mayReviseSchema : Authority → Nat → Nat → Prop

/-- The current recognized view accepts only a current record interpreted under
the ledger's active schema version. Old history is not silently reused. -/
def currentlyRecognized
    {ClaimId Entity Relation Value Evidence Provenance Authority : Type u}
    (ledger : Ledger ClaimId Entity Relation Value Evidence Provenance Authority)
    (claimId : ClaimId) : Prop :=
  ∃ record, ledger.current claimId = some record ∧
    record.status = .recognized ∧ record.ontologyVersion = ledger.schemaVersion

/-- Commit a governance-authorized claim update. The authorizing proof is a
required input, the full record is appended to history, and the current view is
updated to the new versioned record. -/
private def recordClaimCore
    {ClaimId Entity Relation Value Evidence Provenance Authority : Type u}
    [DecidableEq ClaimId]
    (ledger : Ledger ClaimId Entity Relation Value Evidence Provenance Authority)
    (claimId : ClaimId) (subject : Entity) (relation : Relation) (value : Value)
    (evidence : Evidence) (provenance : Provenance) (actor : Authority)
    (status : RecognitionStatus) :
    Ledger ClaimId Entity Relation Value Evidence Provenance Authority :=
  let record : ClaimRecord ClaimId Entity Relation Value Evidence Provenance Authority :=
    { claimId := claimId
      subject := subject
      relation := relation
      value := value
      evidence := evidence
      provenance := provenance
      authorizedBy := actor
      ontologyVersion := ledger.schemaVersion
      status := status }
  { ledger with
      history := ledger.history ++ [.claimRecorded record]
      current := Function.update ledger.current claimId (some record) }

/-- The guarded form of claim recording. Only a proof accepted by the supplied
governance rules permits an update. -/
def authorizedRecordClaim
    {ClaimId Entity Relation Value Evidence Provenance Authority : Type u}
    [DecidableEq ClaimId]
    (rules : AuthorityRules ClaimId Evidence Authority)
    (ledger : Ledger ClaimId Entity Relation Value Evidence Provenance Authority)
    (claimId : ClaimId) (subject : Entity) (relation : Relation) (value : Value)
    (evidence : Evidence) (provenance : Provenance) (actor : Authority)
    (status : RecognitionStatus)
    (_hauth : rules.mayRecord actor claimId evidence status) :
    Ledger ClaimId Entity Relation Value Evidence Provenance Authority :=
  recordClaimCore ledger claimId subject relation value evidence provenance actor status

/-- Advance the schema only with governance authorization. The old records and
current view are preserved; their recognized status is re-evaluated against the
new version. -/
def reviseSchema
    {ClaimId Entity Relation Value Evidence Provenance Authority : Type u}
    (rules : AuthorityRules ClaimId Evidence Authority)
    (ledger : Ledger ClaimId Entity Relation Value Evidence Provenance Authority)
    (actor : Authority)
    (_hauth : rules.mayReviseSchema actor ledger.schemaVersion (ledger.schemaVersion + 1)) :
    Ledger ClaimId Entity Relation Value Evidence Provenance Authority :=
  { ledger with
      schemaVersion := ledger.schemaVersion + 1
      history := ledger.history ++
        [.schemaRevised ledger.schemaVersion (ledger.schemaVersion + 1) actor] }

theorem recordClaim_appends_history
    {ClaimId Entity Relation Value Evidence Provenance Authority : Type u}
    [DecidableEq ClaimId]
    (ledger : Ledger ClaimId Entity Relation Value Evidence Provenance Authority)
    (claimId : ClaimId) (subject : Entity) (relation : Relation) (value : Value)
    (evidence : Evidence) (provenance : Provenance) (actor : Authority)
    (status : RecognitionStatus) :
    (recordClaimCore ledger claimId subject relation value evidence provenance actor status).history =
      ledger.history ++
        [.claimRecorded
          { claimId := claimId
            subject := subject
            relation := relation
            value := value
            evidence := evidence
            provenance := provenance
            authorizedBy := actor
            ontologyVersion := ledger.schemaVersion
            status := status }] := by
  rfl

theorem recordClaim_increments_history
    {ClaimId Entity Relation Value Evidence Provenance Authority : Type u}
    [DecidableEq ClaimId]
    (ledger : Ledger ClaimId Entity Relation Value Evidence Provenance Authority)
    (claimId : ClaimId) (subject : Entity) (relation : Relation) (value : Value)
    (evidence : Evidence) (provenance : Provenance) (actor : Authority)
    (status : RecognitionStatus) :
    (recordClaimCore ledger claimId subject relation value evidence provenance actor status).history.length =
      ledger.history.length + 1 := by
  simp [recordClaimCore]

theorem recordClaim_is_current
    {ClaimId Entity Relation Value Evidence Provenance Authority : Type u}
    [DecidableEq ClaimId]
    (ledger : Ledger ClaimId Entity Relation Value Evidence Provenance Authority)
    (claimId : ClaimId) (subject : Entity) (relation : Relation) (value : Value)
    (evidence : Evidence) (provenance : Provenance) (actor : Authority)
    (status : RecognitionStatus) :
    ∃ record, (recordClaimCore ledger claimId subject relation value evidence provenance actor status).current claimId = some record ∧ record.status = status ∧
        record.ontologyVersion = ledger.schemaVersion := by
  let newRecord : ClaimRecord ClaimId Entity Relation Value Evidence Provenance Authority :=
    { claimId := claimId
      subject := subject
      relation := relation
      value := value
      evidence := evidence
      provenance := provenance
      authorizedBy := actor
      ontologyVersion := ledger.schemaVersion
      status := status }
  refine ⟨newRecord, ?_, rfl, rfl⟩
  simp [recordClaimCore, newRecord, Function.update_self]

theorem reviseSchema_increments_version
    {ClaimId Entity Relation Value Evidence Provenance Authority : Type u}
    (rules : AuthorityRules ClaimId Evidence Authority)
    (ledger : Ledger ClaimId Entity Relation Value Evidence Provenance Authority)
    (actor : Authority)
    (hauth : rules.mayReviseSchema actor ledger.schemaVersion (ledger.schemaVersion + 1)) :
    (reviseSchema rules ledger actor hauth).schemaVersion = ledger.schemaVersion + 1 := rfl

theorem reviseSchema_preserves_history
    {ClaimId Entity Relation Value Evidence Provenance Authority : Type u}
    (rules : AuthorityRules ClaimId Evidence Authority)
    (ledger : Ledger ClaimId Entity Relation Value Evidence Provenance Authority)
    (actor : Authority)
    (hauth : rules.mayReviseSchema actor ledger.schemaVersion (ledger.schemaVersion + 1)) :
    ∃ suffix, (reviseSchema rules ledger actor hauth).history = ledger.history ++ suffix := by
  exact ⟨[.schemaRevised ledger.schemaVersion (ledger.schemaVersion + 1) actor], rfl⟩

theorem schema_revision_requires_reconsideration
    {ClaimId Entity Relation Value Evidence Provenance Authority : Type u}
    (rules : AuthorityRules ClaimId Evidence Authority)
    (ledger : Ledger ClaimId Entity Relation Value Evidence Provenance Authority)
    (actor : Authority)
    (hauth : rules.mayReviseSchema actor ledger.schemaVersion (ledger.schemaVersion + 1))
    (claimId : ClaimId) (record : ClaimRecord ClaimId Entity Relation Value Evidence Provenance Authority)
    (hcurrent : ledger.current claimId = some record)
    (_hrecognized : record.status = .recognized)
    (holdVersion : record.ontologyVersion = ledger.schemaVersion) :
    ¬ currentlyRecognized (reviseSchema rules ledger actor hauth) claimId := by
  intro hnew
  obtain ⟨newRecord, hnewCurrent, _, hnewVersion⟩ := hnew
  have hsame : record = newRecord := Option.some.inj (hcurrent.symm.trans (by simpa [reviseSchema] using hnewCurrent))
  rw [← hsame] at hnewVersion
  simp [reviseSchema] at hnewVersion
  rw [holdVersion] at hnewVersion
  exact (Nat.ne_of_lt (Nat.lt_succ_self ledger.schemaVersion)) hnewVersion

end OWRV.ExternalizedLedger
