import OpenWorldRecursiveViability.ROIE.ExternalizedLedger

/-! Selected axiom audit for append-only externalized ledgers. -/

#print axioms OWRV.ExternalizedLedger.recordClaim_appends_history
#print axioms OWRV.ExternalizedLedger.recordClaim_increments_history
#print axioms OWRV.ExternalizedLedger.recordClaim_is_current
#print axioms OWRV.ExternalizedLedger.reviseSchema_increments_version
#print axioms OWRV.ExternalizedLedger.reviseSchema_preserves_history
#print axioms OWRV.ExternalizedLedger.schema_revision_requires_reconsideration
