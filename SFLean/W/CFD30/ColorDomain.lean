module

public import SFLean.W.CFD30.Slices
public import SFLean.Full.Contrib.CFD30.CoreSlices
public import SFLean.Full.Contrib.CFD.Localization

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD30

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16 SFLean.Full.Contrib.CFD30

theorem InsideSliceDomainStatement_of_core (h : InsideCoreSlicesStatement) :
    SFLean.Full.Contrib.DEDUP16.InsideSliceDomainStatement := by
  intro g hg r J O hO m hm j u hu
  apply coordinateJetSlice_closed_extension
    (insideCoordinates_measurePreserving g j) (insideIndex j)
    (SFLean.Full.W.AFD27.colorJet hm (SFLean.Full.W.THW071.firstLabels J j.val))
    (formDomain_closed g r j.val O true) ?_ hu
  exact h g hg r J O hO m hm j

theorem OutsideSliceDomainStatement_of_core (h : OutsideCoreSlicesStatement) :
    SFLean.Full.Contrib.DEDUP16.OutsideSliceDomainStatement := by
  intro g hg r J O hO m hm j u hu
  apply coordinateJetSlice_closed_extension
    (outsideCoordinates_measurePreserving g j) (outsideIndex j)
    (SFLean.Full.W.AFD27.colorJet hm (SFLean.Full.W.THW071.firstLabels J j.val))
    (formDomain_closed g r (J-j.val) univ true) ?_ hu
  exact h g hg r J O hO m hm j

theorem ColorMarginalDomainsStatement_of_core_slices
    (hi : InsideCoreSlicesStatement) (ho : OutsideCoreSlicesStatement) :
    SFLean.Full.Contrib.DEDUP.ColorMarginalDomainsStatement :=
  SFLean.Full.W.DEDUP16.ColorMarginalDomainsStatement_of_residuals
    (InsideSliceDomainStatement_of_core hi) (OutsideSliceDomainStatement_of_core ho)
    ColorSlicePairingStatement_holds

theorem ColorDomainStatement_of_core_slices
    (hi : InsideCoreSlicesStatement) (ho : OutsideCoreSlicesStatement) :
    SFLean.Full.Contrib.CFD.ColorDomainStatement := by
  intro hke p _
  exact ColorMarginalDomainsStatement_of_core_slices hi ho hke p

end SFLean.Full.W.CFD30
