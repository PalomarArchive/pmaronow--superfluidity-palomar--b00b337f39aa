module

public import SFLean.Full.Contrib.CRM.Spectral

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CRM
open SFLean.Full.Thermal.Energy

def MassAt (g : Geometry) (C : ℝ) : Prop :=
  ∀ r w, 0 < r → orbitalValid g w → ∀ j k,
    C*w.bound*k*r^3 ≤ 1/4 → ∀ X : Config j, localOccupancy g r w X ≤ k →
      Integrable (fun y => rawOrbital g r w X y^2) (pointLaw g) ∧ 3/4 ≤ fiberMass g r w X

def GradientAt (g : Geometry) (C : ℝ) : Prop :=
  ∀ r w, 0 < r → orbitalValid g w → ∀ j k, C*w.bound*k*r^3 ≤ 1/4 →
    ∀ᵐ X ∂configLaw g j, localOccupancy g r w X ≤ k →
      Integrable (fun y => normalizedOrbital g r w X y^2) (pointLaw g) ∧
      (∫ y, normalizedOrbital g r w X y^2 ∂pointLaw g) = 1 ∧
      (∀ᵐ y ∂pointLaw g, DifferentiableAt ℝ
        (fun Y : Config (j+1) => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ))
        (Fin.cons y X)) ∧
      (∀ p : Direction (j+1), Integrable (fun y =>
        ‖derivative (j+1) (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ))
          p (Fin.cons y X)‖^2) (pointLaw g)) ∧
      ∑ p : Direction (j+1), ∫ y,
        ‖derivative (j+1) (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ))
          p (Fin.cons y X)‖^2 ∂pointLaw g ≤ C*(w.cost+w.bound*k*r)

def DomainAt (g : Geometry) : Prop :=
  ∀ r w j (u : Jet g j), 0 < r → orbitalValid g w →
    u ∈ formDomain g r j univ false →
    (∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → 3/4 ≤ fiberMass g r w X) →
    ∃ v ∈ formDomain g r (j+1) univ false, insertionRelation r w u v

def InsertionAt (g : Geometry) (C : ℝ) : Prop :=
  ∀ r w j k (u : Jet g j), 0 < r → orbitalValid g w →
    C*w.bound*k*r^3 ≤ 1/4 → u ∈ formDomain g r j univ false →
    (∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → localOccupancy g r w X ≤ k) →
    ∃ v ∈ formDomain g r (j+1) univ false,
      insertionRelation r w u v ∧ ‖v.1‖ = ‖u.1‖ ∧
      kinetic v ≤ kinetic u+C*(w.cost+w.bound*k*r)*‖u.1‖^2 ∧
      (∀ᵐ X ∂configLaw g j,
        Integrable (fun y => ‖v.1 (Fin.cons y X)‖^2) (pointLaw g) ∧
        (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw g) = ‖u.1 X‖^2) ∧
      ((∀ π : Equiv.Perm (Fin j),
          (fun X => u.1 (fun i => X (π i))) =ᵐ[configLaw g j] u.1) →
        ∀ π : Equiv.Perm (Fin j),
          (fun Y => v.1 (Fin.cons (Y 0) (fun i => Fin.tail Y (π i))))
            =ᵐ[configLaw g (j+1)] v.1)

def CutoffMassStatement : Prop := SFLean.Full.Fix2.THM1.CutoffMassStatementV2

def NormalizationGradientStatement : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ C0 : ℝ, 1 ≤ C0 →
    ∀ g, geometryValid g → MassAt g C0 → GradientAt g (max C0 c)

def InsertionDomainStatement : Prop := SFLean.Full.Thermal.Energy.InsertionDomainStatement

def NormalizedInsertionStatement : Prop :=
  ∀ g, geometryValid g → DomainAt g → ∀ C : ℝ, 1 ≤ C →
    MassAt g C → GradientAt g C → InsertionAt g C

def NonzeroSectorsStatement : Prop :=
  ∀ p : Parameters, parametersValid p → 1 ≤ p.alpha →
    ∀ C : ℝ, 1 ≤ C → InsertionAt p.geometry C →
      (4*C)*p.alpha^3/(density p)^2 ≤ 1/4 → VolumeOrbitalStatement p →
      SFLean.Full.Thermal.Energy.NonzeroSectorsStatement p

def bulkProfile (g : SFLean.Full.Defs.Paths.R3 → ℝ) : Point → ℝ :=
  fun x => g (WithLp.toLp 2 x)

/-- Transport a prescribed cutoff, retaining its energy and its volume bound. -/
def BulkOrbitalStatement : Prop :=
  ∀ U : Set SFLean.Full.Defs.Paths.R3, IsOpen U → Bornology.IsBounded U → U.Nonempty →
    ∀ g : SFLean.Full.Defs.Paths.R3 → ℝ,
    SFLean.Full.Challenge.V2.Stiffness.BulkCutoff U g →
    SFLean.Full.Challenge.V2.Stiffness.cutoffEnergy g ≤ 1 →
    ∃ w : Orbital, orbitalValid (.container (coordinates U)) w ∧
      w.bound ≤ 2/size (.container (coordinates U)) ∧ w.cost ≤ 1

def PlaneWaveMapsStatement : Prop :=
  ∀ p : Parameters, parametersValid p → ∀ w, orbitalValid p.geometry w →
    ∀ j, 1 ≤ j → ∀ modes : Finset Point,
    SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 p.geometry modes →
    ∃ f : FrameData p.geometry j,
      f.frequencies = modes ∧ PlaneWaveInsertionStatement p j f w

def FrameEnergyStatement : Prop :=
  ∀ p : Parameters, parametersValid p → 1 ≤ p.alpha →
    ∀ C : ℝ, 1 ≤ C → InsertionAt p.geometry C →
    (4*C)*p.alpha^3/(density p)^2 ≤ 1/4 →
    ∀ w, orbitalValid p.geometry w → w.bound ≤ 2/size p.geometry → w.cost ≤ 1 →
    ∀ j, 1 ≤ j → j ≤ 2*p.N → ∀ f : FrameData p.geometry j,
      SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 p.geometry f.frequencies →
      PlaneWaveInsertionStatement p j f w →
      SFLean.Full.Thermal.Energy.FrameEnergyStatement p j f (5*C)

end SFLean.Full.Contrib.CRM
