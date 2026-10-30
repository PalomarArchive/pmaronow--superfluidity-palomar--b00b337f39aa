module

public import SFLean.Full.Contrib.CFD.Localization
public import SFLean.W.CFD31.Ensemble

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CFD31
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16 SFLean.Full.W.THW071

/-- The first-coordinate product-rule slice retains the physical Dirichlet form domain. -/
def InsideSliceDomainStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    ∀ J O m (hm : masksValid p.geometry O m) (j : Fin (J+1)) (u : Jet p.geometry J),
    u ∈ formDomain p.geometry (radius p) J univ true →
      ∀ᵐ Z ∂configLaw p.geometry (J-j.val),
        coordinateJetSlice (insideCoordinates j) (insideIndex j)
          (SFLean.Full.W.AFD27.colorJet hm (firstLabels J j.val) u) Z ∈
            formDomain p.geometry (radius p) j.val univ true

/-- The last-coordinate product-rule slice retains the physical Dirichlet form domain. -/
def OutsideSliceDomainStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    ∀ J O m (hm : masksValid p.geometry O m) (j : Fin (J+1)) (u : Jet p.geometry J),
    u ∈ formDomain p.geometry (radius p) J univ true →
      ∀ᵐ Z ∂configLaw p.geometry j.val,
        coordinateJetSlice (outsideCoordinates j) (outsideIndex j)
          (SFLean.Full.W.AFD27.colorJet hm (firstLabels J j.val) u) Z ∈
            formDomain p.geometry (radius p) (J-j.val) univ true

end SFLean.Full.Contrib.CFD31
