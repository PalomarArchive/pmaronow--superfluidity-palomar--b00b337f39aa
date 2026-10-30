module

public import SFLean.Full.Contrib.ARM.Insertion
public import SFLean.Full.Contrib.AFD.Penalty

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.DEDUP
open SFLean.Full.Thermal.Energy

def MassAt (g : Geometry) (C : ℝ) : Prop :=
  ∀ r w, 0 < r → orbitalValid g w → ∀ j k,
    C * w.bound * k * r ^ 3 ≤ 1/4 → ∀ X : Config j, localOccupancy g r w X ≤ k →
      Integrable (fun y => rawOrbital g r w X y ^ 2) (pointLaw g) ∧
      3/4 ≤ fiberMass g r w X

def GradientAt (g : Geometry) (C : ℝ) : Prop :=
  ∀ r w, 0 < r → orbitalValid g w → ∀ j k,
    C * w.bound * k * r ^ 3 ≤ 1/4 →
    ∀ᵐ X ∂configLaw g j, localOccupancy g r w X ≤ k →
      Integrable (fun y => normalizedOrbital g r w X y ^ 2) (pointLaw g) ∧
      (∫ y, normalizedOrbital g r w X y ^ 2 ∂pointLaw g) = 1 ∧
      (∀ᵐ y ∂pointLaw g, DifferentiableAt ℝ
        (fun Y : Config (j+1) => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)) (Fin.cons y X)) ∧
      (∀ p : Direction (j+1), Integrable (fun y =>
        ‖derivative (j+1) (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ))
          p (Fin.cons y X)‖ ^ 2) (pointLaw g)) ∧
      ∑ p : Direction (j+1), ∫ y,
        ‖derivative (j+1) (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ))
          p (Fin.cons y X)‖ ^ 2 ∂pointLaw g ≤ C * (w.cost + w.bound*k*r)

def DomainAt (g : Geometry) : Prop :=
  ∀ r w j (u : Jet g j), 0 < r → orbitalValid g w →
    u ∈ formDomain g r j univ false →
    (∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → 3/4 ≤ fiberMass g r w X) →
    ∃ v ∈ formDomain g r (j+1) univ false, insertionRelation r w u v

def InsertionAt (g : Geometry) (C : ℝ) : Prop :=
  ∀ r w j k (u : Jet g j), 0 < r → orbitalValid g w →
    C * w.bound * k * r ^ 3 ≤ 1/4 → u ∈ formDomain g r j univ false →
    (∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → localOccupancy g r w X ≤ k) →
    ∃ v ∈ formDomain g r (j+1) univ false,
      insertionRelation r w u v ∧ ‖v.1‖ = ‖u.1‖ ∧
      kinetic v ≤ kinetic u + C*(w.cost + w.bound*k*r)*‖u.1‖^2 ∧
      (∀ᵐ X ∂configLaw g j,
        Integrable (fun y => ‖v.1 (Fin.cons y X)‖^2) (pointLaw g) ∧
        (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw g) = ‖u.1 X‖^2) ∧
      ((∀ π : Equiv.Perm (Fin j),
          (fun X => u.1 (fun i => X (π i))) =ᵐ[configLaw g j] u.1) →
        ∀ π : Equiv.Perm (Fin j),
        (fun Y => v.1 (Fin.cons (Y 0) (fun i => Fin.tail Y (π i)))) =ᵐ[configLaw g (j+1)] v.1)

/-- One mass constant for both geometries. -/
def CutoffMassStatement : Prop := SFLean.Full.Fix2.THM1.CutoffMassStatementV2

/-- Choose the enlargement uniformly; only local mass evidence is used afterwards. -/
def NormalizationGradientStatement : Prop :=
  ∀ C0 : ℝ, 1 ≤ C0 → ∃ C : ℝ, C0 ≤ C ∧
    ∀ g, geometryValid g → MassAt g C0 → GradientAt g C

/-- The closed-domain multiplier construction for both geometries. -/
def InsertionDomainStatement : Prop := SFLean.Full.Thermal.Energy.InsertionDomainStatement

/-- Local normalization assembly, retaining the supplied numerical constant. -/
def NormalizedInsertionAssemblyStatement : Prop :=
  ∀ g, geometryValid g → ∀ C : ℝ, 1 ≤ C →
    MassAt g C → GradientAt g C → DomainAt g → InsertionAt g C

/-- The phase energy calculation uses the local insertion, not mass evidence elsewhere. -/
def FrameEnergyStatement : Prop :=
  ∀ p j (f : FrameData p.geometry j) w C Cins,
    SFLean.Full.Fix2.THM1.insertionRegimeV2 p (4*C) → 1 ≤ C →
    InsertionAt p.geometry C → orbitalValid p.geometry w →
    w.bound ≤ 2/size p.geometry → w.cost ≤ 1 →
    1 ≤ j → j ≤ 2*p.N → 5*C ≤ Cins →
    SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 p.geometry f.frequencies →
    PlaneWaveInsertionStatement p j f w →
      SFLean.Full.Thermal.Energy.FrameEnergyStatement p j f Cins

end SFLean.Full.Contrib.DEDUP
