module

public import SFLean.Full.Contrib.ACAL.Profiles
public import SFLean.W.AFD27.ColorJets
public import SFLean.W.AFD28.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.DEDUP17
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- The kinetic trace of a fixed number sector, before summing the IMS identity. -/
def SectorKineticReadoutStatement : Prop :=
  ∀ p, parametersValid p →
    ∀ J O m (σ : State p.geometry J) l (hm : masksValid p.geometry O m),
    stateValid (radius p) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid p O l → ∀ j : Fin (J+1),
      l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j)) =
        (Nat.choose J j.val : ℝ) * ∑' k, σ.weight k *
          kinetic (SFLean.Full.W.AFD27.colorJet hm
            (SFLean.Full.W.THW071.firstLabels J j.val) (σ.vector k))

/-- The complete position laws of the two positive conditional color sectors. -/
def ColorPositionMarginalsStatement : Prop :=
  ∀ p, parametersValid p →
    ∀ J O m (σ : State p.geometry J) l,
    masksValid p.geometry O m → stateValid (radius p) univ σ →
    localizationRelation σ m l → localizationValid p O l →
    ∀ j : Fin (J+1), 0 < l.weight j →
      ENNReal.ofReal (l.weight j) • positionLaw (l.inside j) =
        Measure.map (SFLean.Full.W.AFD28.firstConfig (Nat.le_of_lt_succ j.isLt))
          ((positionLaw σ).withDensity (fun X =>
            ENNReal.ofReal ((Nat.choose J j.val : ℝ) * sectorFactor m j.val X ^ 2))) ∧
      ENNReal.ofReal (l.weight j) • positionLaw (l.outside j) =
        Measure.map (SFLean.Full.W.AFD28.lastConfig (Nat.le_of_lt_succ j.isLt))
          ((positionLaw σ).withDensity (fun X =>
            ENNReal.ofReal ((Nat.choose J j.val : ℝ) * sectorFactor m j.val X ^ 2)))

end SFLean.Full.Contrib.DEDUP17
