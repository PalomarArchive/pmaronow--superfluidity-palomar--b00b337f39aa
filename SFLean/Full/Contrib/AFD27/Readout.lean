module

public import SFLean.Full.Contrib.AFD.Localization
public import SFLean.W.AFD27.ColorJets

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD27
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.AFD27 SFLean.Full.W.THW071

/-- The kinetic trace of each prescribed pair of conditional marginal kernels. -/
def SectorKineticReadoutStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (AFD.energy q) →
    ∀ J O m (σ : State (AFD.energy q).geometry J) l
      (hm : masksValid (AFD.energy q).geometry O m),
    stateValid (radius (AFD.energy q)) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid (AFD.energy q) O l →
    ∀ j : Fin (J+1),
      l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j)) =
        (Nat.choose J j.val : ℝ) * ∑' k, σ.weight k *
          kinetic (colorJet hm (firstLabels J j.val) (σ.vector k))

end SFLean.Full.Contrib.AFD27
