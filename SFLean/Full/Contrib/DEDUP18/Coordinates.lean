module

public import SFLean.Full.Contrib.ACAL.Profiles
public import SFLean.Full.Contrib.AFD29.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.DEDUP18
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.AFD29

/-- Physical number-register identities, without a density requirement on the joint blocks. -/
def ColorRegisterRelation {g : Geometry} {J : ℕ} (σ : State g J) (m : Masks)
    (l : LocalizationData g J) (d : ColorCoordinates g J) : Prop :=
  Entropy.OrthogonalSectors d.projection ∧
  (∀ j, Entropy.sectorWeight (Entropy.coordinateBasis _) d.projection
    (encodedInput d σ) j = l.weight j) ∧
  ∀ j, 0 < l.weight j →
    Entropy.sectorState (Entropy.coordinateBasis _) d.projection (encodedInput d σ) j =
      Entropy.isometricImage (d.jointImage j) (d.joint j) ∧
    ColorJointKernelRepresents σ m d j (l.weight j)

/-- Construct the physical number register uniformly on both geometries. -/
def ColorRegisterDilationStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    ∀ J O m (σ : State p.geometry J) l,
      masksValid p.geometry O m → stateValid (radius p) univ σ → finiteKinetic σ →
      localizationRelation σ m l → localizationValid p O l →
      ∃ d : ColorCoordinates p.geometry J, ColorRegisterRelation σ m l d

/-- Identify the two coefficient partial traces of the represented physical sector kernel. -/
def ColorPartialTraceStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    ∀ J O m (σ : State p.geometry J) l (d : ColorCoordinates p.geometry J),
      masksValid p.geometry O m → stateValid (radius p) univ σ → finiteKinetic σ →
      localizationRelation σ m l → localizationValid p O l →
      ColorRegisterRelation σ m l d → ∀ j, 0 < l.weight j →
        Entropy.Marginal (Equiv.refl _) (d.joint j) (encodedInside d l j) ∧
        Entropy.Marginal (Equiv.prodComm ℕ ℕ) (d.joint j) (encodedOutside d l j)

end SFLean.Full.Contrib.DEDUP18
