module

public import SFLean.Full.Contrib.DEDUP.Spatial

@[expose] public section

noncomputable section
namespace SFLean.Full.W.DEDUP
open SFLean.Full.Contrib

theorem ColorDomainStatement_of_common (h : DEDUP.ColorMarginalDomainsStatement) :
    AFD.ColorDomainStatement := by
  intro hk q _
  exact h hk (AFD.energy q)

theorem ColorMarginalDomainsStatement_of_common (h : DEDUP.ColorMarginalDomainsStatement) :
    ACAL.ColorMarginalDomainsStatement := by
  intro hk p
  exact h (hk (1/3) (by norm_num)) p

theorem afd_SpatialObservablesStatement_of_common (h : DEDUP.SpatialObservablesStatement) :
    AFD.SpatialObservablesStatement := by
  intro hk q _
  exact h hk (AFD.energy q)

theorem SpatialObservablesStatement_of_common (h : DEDUP.SpatialObservablesStatement) :
    ACAL.SpatialObservablesStatement := by
  intro hk _ p
  exact h (hk (1/3) (by norm_num)) p

end SFLean.Full.W.DEDUP
