module

public import SFLean.Full.Contrib.DEDUP17.Readout
public import SFLean.Full.Contrib.DEDUP18.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.Contrib.RESID2
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.AFD29 SFLean.Full.Contrib.DEDUP18

def ContainerSectorKineticReadoutStatement : Prop :=
  ∀ p, parametersValid p → (∃ U : Set Point, p.geometry = .container U) →
    ∀ J O m (σ : State p.geometry J) l (hm : masksValid p.geometry O m),
    stateValid (radius p) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid p O l → ∀ j : Fin (J+1),
      l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j)) =
        (Nat.choose J j.val : ℝ) * ∑' k, σ.weight k *
          kinetic (SFLean.Full.W.AFD27.colorJet hm
            (SFLean.Full.W.THW071.firstLabels J j.val) (σ.vector k))

def ContainerColorRegisterDilationStatement : Prop :=
  ∀ p : Parameters, parametersValid p → (∃ U : Set Point, p.geometry = .container U) →
    ∀ J O m (σ : State p.geometry J) l,
      masksValid p.geometry O m → stateValid (radius p) univ σ → finiteKinetic σ →
      localizationRelation σ m l → localizationValid p O l →
      ∃ d : ColorCoordinates p.geometry J, ColorRegisterRelation σ m l d

def ContainerColorPartialTraceStatement : Prop :=
  ∀ p : Parameters, parametersValid p → (∃ U : Set Point, p.geometry = .container U) →
    ∀ J O m (σ : State p.geometry J) l (d : ColorCoordinates p.geometry J),
      masksValid p.geometry O m → stateValid (radius p) univ σ → finiteKinetic σ →
      localizationRelation σ m l → localizationValid p O l →
      ColorRegisterRelation σ m l d → ∀ j, 0 < l.weight j →
        Entropy.Marginal (Equiv.refl _) (d.joint j) (encodedInside d l j) ∧
        Entropy.Marginal (Equiv.prodComm ℕ ℕ) (d.joint j) (encodedOutside d l j)

end SFLean.Full.Contrib.RESID2
