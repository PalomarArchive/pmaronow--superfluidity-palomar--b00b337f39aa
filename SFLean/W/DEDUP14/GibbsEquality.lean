module

public import SFLean.Full.Contrib.ACAL.Energy
public import SFLean.W.AFD14.GibbsEquality

@[expose] public section

namespace SFLean.Full.W.DEDUP14

/-- The existing sector equalities apply uniformly to both physical geometries. -/
theorem GibbsEqualityStatement_holds : SFLean.Full.Contrib.ACAL.GibbsEqualityStatement := by
  intro p d hp hb _ j W hW hg
  by_cases hj : j = 0
  · subst j
    exact SFLean.Full.W.AFD14.gibbs_equality_vacuum p d W hg
  · exact SFLean.Full.W.AFD14.gibbs_equality_positive p d hp.2.2.2.1 hb j hj W hW hg

end SFLean.Full.W.DEDUP14
