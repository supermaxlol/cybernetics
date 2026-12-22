/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
/-!
# Reflexive Ontology and Institutional Evolution: core distinctions

This module establishes typed boundaries for a future ROIE model. It separates material claims,
evidence, institutional decisions, normative judgments, plural ontology versions, and translations.

The countermodels below prove only that the listed implications do not follow from the bare schema.
They do not establish facts about any real entity, institution, or classification. Model-specific
implications may still be proved after their assumptions are stated.
-/

namespace OWRV.ROIE

universe u v w

/-- A material claim is a proposition about the condition of one persistent entity. -/
structure MaterialClaim (Entity : Type u) (Condition : Entity → Type v) where
  subject : Entity
  statement : Condition subject → Prop

/-- The material world records which entities exist and their current conditions. -/
structure MaterialWorld (Entity : Type u) (Condition : Entity → Type v) where
  materiallyExists : Entity → Prop
  condition : (e : Entity) → Condition e

/-- Material validity is evaluated against the actual world state. -/
def MateriallyTrue {Entity : Type u} {Condition : Entity → Type v}
    (world : MaterialWorld Entity Condition) (claim : MaterialClaim Entity Condition) : Prop :=
  world.materiallyExists claim.subject ∧ claim.statement (world.condition claim.subject)

/-- Evidence has an explicit support relation and an integrity proposition. -/
structure Evidence (Claim : Type u) where
  supports : Claim → Prop
  integrity : Prop

/-- Epistemic support is distinct from material truth and evidence integrity. -/
def EpistemicallySupported {Claim : Type u} (evidence : Evidence Claim) (claim : Claim) : Prop :=
  evidence.supports claim

/-- Institutional statuses are outputs of an explicit recognition procedure. -/
inductive InstitutionalStatus where
  | recognized
  | rejected
  | pending
  deriving DecidableEq, Repr

/-- A recognition rule is tied to a jurisdiction and ontology version. -/
structure RecognitionRule (Claim : Type u) where
  jurisdiction : String
  ontologyVersion : Nat
  decide : Claim → Evidence Claim → InstitutionalStatus

/-- Recognition means that the specified rule returns the recognized status. -/
def InstitutionallyRecognized {Claim : Type u} (rule : RecognitionRule Claim)
    (claim : Claim) (evidence : Evidence Claim) : Prop :=
  rule.decide claim evidence = .recognized

/-- The recognition predicate records exactly which explicit rule was applied. -/
theorem recognition_is_rule_output {Claim : Type u} (rule : RecognitionRule Claim)
    (claim : Claim) (evidence : Evidence Claim) :
    InstitutionallyRecognized rule claim evidence ↔
      rule.decide claim evidence = .recognized := Iff.rfl

/-- Normative legitimacy is supplied by an explicit normative standard, not by recognition alone. -/
structure NormativeStandard (Claim : Type u) where
  legitimate : Claim → Evidence Claim → Prop

/-- An ontology is institution- and purpose-specific, and carries an explicit semantic version. -/
structure Ontology (Entity : Type u) where
  institution : String
  purpose : String
  version : Nat
  Category : Type v
  Attribute : Type w
  classifies : Entity → Category → Prop
  hasAttribute : Entity → Attribute → Prop

/-- A representation keeps its material subject while using one ontology's category system. -/
structure Representation {Entity : Type u} (ontology : Ontology Entity) where
  subject : Entity
  category : ontology.Category
  classification : ontology.classifies subject category

/-- A translation is a relation, so mappings may be partial and many-to-many. -/
structure OntologyTranslation {Entity : Type u}
    (source target : Ontology Entity) where
  maps : source.Category → target.Category → Prop

/-- Classification agreement is an explicit property to prove for a particular translation. -/
def ClassificationPreserving {Entity : Type u} {source target : Ontology Entity}
    (translation : OntologyTranslation source target) : Prop :=
  ∀ entity sourceCategory targetCategory,
    translation.maps sourceCategory targetCategory →
      (source.classifies entity sourceCategory ↔ target.classifies entity targetCategory)

/-- A translation may omit a source category; this predicate makes omission inspectable. -/
def UnmappedCategory {Entity : Type u} {source target : Ontology Entity}
    (translation : OntologyTranslation source target) (category : source.Category) : Prop :=
  ∀ targetCategory, ¬ translation.maps category targetCategory

/-- A translation may merge distinct source categories into one target category. -/
def MergedCategories {Entity : Type u} {source target : Ontology Entity}
    (translation : OntologyTranslation source target)
    (left right : source.Category) (targetCategory : target.Category) : Prop :=
  left ≠ right ∧ translation.maps left targetCategory ∧ translation.maps right targetCategory

/-- A proposition ledger keeps validity questions separate until a model supplies links. -/
structure ValidityProfile where
  materialExistence : Prop
  materialConditionCorrect : Prop
  evidenceIntegrity : Prop
  evidenceSupportsClaim : Prop
  claimTrue : Prop
  institutionallyRecognized : Prop
  normativelyLegitimate : Prop
  productive : Prop
  financeable : Prop
  internallyConsistent : Prop
  representationallyAdequate : Prop

/-- Countermodel: recognition can hold while material existence is false. -/
def recognizedButAbsent : ValidityProfile where
  materialExistence := False
  materialConditionCorrect := False
  evidenceIntegrity := False
  evidenceSupportsClaim := False
  claimTrue := False
  institutionallyRecognized := True
  normativelyLegitimate := False
  productive := False
  financeable := False
  internallyConsistent := True
  representationallyAdequate := False

/-- Countermodel: recognition can hold while the claimed material condition is wrong. -/
theorem recognition_does_not_imply_material_existence :
    ¬ ∀ profile : ValidityProfile,
      profile.institutionallyRecognized → profile.materialExistence := by
  intro h
  exact h recognizedButAbsent trivial

/-- Countermodel: recognition does not establish an entity's actual condition. -/
theorem recognition_does_not_imply_material_condition :
    ¬ ∀ profile : ValidityProfile,
      profile.institutionallyRecognized → profile.materialConditionCorrect := by
  intro h
  exact h recognizedButAbsent trivial

/-- Countermodel: an intact evidential record need not make its claim true. -/
def intactEvidenceForFalseClaim : ValidityProfile where
  materialExistence := True
  materialConditionCorrect := False
  evidenceIntegrity := True
  evidenceSupportsClaim := True
  claimTrue := False
  institutionallyRecognized := False
  normativelyLegitimate := False
  productive := False
  financeable := False
  internallyConsistent := True
  representationallyAdequate := False

theorem evidence_integrity_does_not_imply_truth :
    ¬ ∀ profile : ValidityProfile,
      profile.evidenceIntegrity → profile.claimTrue := by
  intro h
  exact h intactEvidenceForFalseClaim trivial

/-- Countermodel: an institution may recognize a claim that lacks epistemic support. -/
theorem recognition_does_not_imply_evidence_support :
    ¬ ∀ profile : ValidityProfile,
      profile.institutionallyRecognized → profile.evidenceSupportsClaim := by
  intro h
  exact h recognizedButAbsent trivial

/-- Countermodel: a productive entity need not satisfy a lender's financing conditions. -/
def productiveButNotFinanceable : ValidityProfile where
  materialExistence := True
  materialConditionCorrect := True
  evidenceIntegrity := True
  evidenceSupportsClaim := True
  claimTrue := True
  institutionallyRecognized := True
  normativelyLegitimate := True
  productive := True
  financeable := False
  internallyConsistent := True
  representationallyAdequate := True

theorem productivity_does_not_imply_financeability :
    ¬ ∀ profile : ValidityProfile, profile.productive → profile.financeable := by
  intro h
  exact h productiveButNotFinanceable trivial

/-- Countermodel: an institution may recognize an asset that is not productive. -/
theorem recognition_does_not_imply_productivity :
    ¬ ∀ profile : ValidityProfile,
      profile.institutionallyRecognized → profile.productive := by
  intro h
  exact h recognizedButAbsent trivial

/-- Countermodel: rule-compliant recognition does not itself establish legitimacy. -/
theorem recognition_does_not_imply_legitimacy :
    ¬ ∀ profile : ValidityProfile,
      profile.institutionallyRecognized → profile.normativelyLegitimate := by
  intro h
  exact h recognizedButAbsent trivial

/-- Countermodel: internal consistency does not establish representational adequacy. -/
theorem consistency_does_not_imply_adequacy :
    ¬ ∀ profile : ValidityProfile,
      profile.internallyConsistent → profile.representationallyAdequate := by
  intro h
  exact h recognizedButAbsent trivial

/-- Two ontologies can classify the same entity differently without a contradiction. -/
def exampleSourceOntology : Ontology Unit where
  institution := "source"
  purpose := "illustration"
  version := 1
  Category := Bool
  Attribute := Empty
  classifies := fun _ category => category = true
  hasAttribute := fun _ attr => Empty.elim attr

def exampleTargetOntology : Ontology Unit where
  institution := "target"
  purpose := "illustration"
  version := 1
  Category := Unit
  Attribute := Empty
  classifies := fun _ _ => False
  hasAttribute := fun _ attr => Empty.elim attr

def exampleLossyTranslation : OntologyTranslation exampleSourceOntology exampleTargetOntology where
  maps := fun _ _ => True

theorem translation_need_not_preserve_classification :
    ¬ ClassificationPreserving exampleLossyTranslation := by
  intro h
  have hsource : exampleSourceOntology.classifies () true := by
    rfl
  have hclass := h () true () trivial
  have htarget : exampleTargetOntology.classifies () () := hclass.mp hsource
  exact htarget

end OWRV.ROIE
