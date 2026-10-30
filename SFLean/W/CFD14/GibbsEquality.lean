module

public import SFLean.Full.Contrib.CFD.Dict
public import SFLean.W.AFD14.GibbsEquality

@[expose] public section

noncomputable section

namespace SFLean.Full.W.CFD14

theorem GibbsEqualityStatement_holds : SFLean.Full.Contrib.CFD.GibbsEqualityStatement := by
  intro p d hp hb _ j W hW hg
  by_cases hj : j = 0
  · subst j
    exact AFD14.gibbs_equality_vacuum p d W hg
  · exact AFD14.gibbs_equality_positive p d hp.2.2.2.1 hb j hj W hW hg

end SFLean.Full.W.CFD14
