module

public import SFLean.Full.Contrib.CRM.Insertion
public import SFLean.W.DEDUP05.Insertion

@[expose] public section

namespace SFLean.Full.W.CRM19

/-- The shared native insertion theorem applies to both CRM geometries. -/
theorem InsertionDomainStatement_holds :
    SFLean.Full.Contrib.CRM.InsertionDomainStatement :=
  SFLean.Full.W.DEDUP05.InsertionDomainStatement_holds

end SFLean.Full.W.CRM19
