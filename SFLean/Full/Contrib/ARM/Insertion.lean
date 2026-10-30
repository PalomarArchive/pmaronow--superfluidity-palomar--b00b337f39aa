module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.THW051.TorusOrbital

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.ARM
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.SUPT

def TorusMassAt (C : ℝ) : Prop :=
  ∀ L : SFLean.Full.Defs.Paths.Length, geometryValid (.torus L) → ∀ r w,
    0 < r → orbitalValid (.torus L) w → ∀ j k,
    C*w.bound*k*r^3 ≤ 1/4 → ∀ X : Config j, localOccupancy (.torus L) r w X ≤ k →
      Integrable (fun y => rawOrbital (.torus L) r w X y ^ 2) (pointLaw (.torus L)) ∧
      3/4 ≤ fiberMass (.torus L) r w X

def TorusGradientAt (C : ℝ) : Prop :=
  ∀ L : SFLean.Full.Defs.Paths.Length, geometryValid (.torus L) → ∀ r w,
    0 < r → orbitalValid (.torus L) w → ∀ j k,
    C*w.bound*k*r^3 ≤ 1/4 →
    ∀ᵐ X ∂configLaw (.torus L) j, localOccupancy (.torus L) r w X ≤ k →
      Integrable (fun y => normalizedOrbital (.torus L) r w X y ^ 2) (pointLaw (.torus L)) ∧
      (∫ y, normalizedOrbital (.torus L) r w X y ^ 2 ∂pointLaw (.torus L)) = 1 ∧
      (∀ᵐ y ∂pointLaw (.torus L), DifferentiableAt ℝ
        (fun Y : Config (j+1) =>
          (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ)) (Fin.cons y X)) ∧
      (∀ p : Direction (j+1), Integrable (fun y =>
        ‖derivative (j+1) (fun Y =>
          (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ))
          p (Fin.cons y X)‖^2) (pointLaw (.torus L))) ∧
      ∑ p : Direction (j+1), ∫ y,
        ‖derivative (j+1) (fun Y =>
          (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ))
          p (Fin.cons y X)‖^2 ∂pointLaw (.torus L) ≤ C*(w.cost+w.bound*k*r)

def TorusInsertionAt (C : ℝ) : Prop :=
  ∀ L : SFLean.Full.Defs.Paths.Length, geometryValid (.torus L) → ∀ r w j k
    (u : Jet (.torus L) j), 0 < r → orbitalValid (.torus L) w →
    C*w.bound*k*r^3 ≤ 1/4 → u ∈ formDomain (.torus L) r j univ false →
    (∀ᵐ X ∂configLaw (.torus L) j, u.1 X ≠ 0 → localOccupancy (.torus L) r w X ≤ k) →
    ∃ v ∈ formDomain (.torus L) r (j+1) univ false,
      insertionRelation r w u v ∧ ‖v.1‖ = ‖u.1‖ ∧
      kinetic v ≤ kinetic u+C*(w.cost+w.bound*k*r)*‖u.1‖^2 ∧
      (∀ᵐ X ∂configLaw (.torus L) j,
        Integrable (fun y => ‖v.1 (Fin.cons y X)‖^2) (pointLaw (.torus L)) ∧
        (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw (.torus L)) = ‖u.1 X‖^2) ∧
      ((∀ π : Equiv.Perm (Fin j),
          (fun X => u.1 (fun i => X (π i))) =ᵐ[configLaw (.torus L) j] u.1) →
        ∀ π : Equiv.Perm (Fin j),
          (fun Y => v.1 (Fin.cons (Y 0) (fun i => Fin.tail Y (π i))))
            =ᵐ[configLaw (.torus L) (j+1)] v.1)

def CutoffMassStatement : Prop := ∃ C : ℝ, 1 ≤ C ∧ TorusMassAt C

def NormalizationGradientStatement : Prop :=
  ∀ C0 : ℝ, 1 ≤ C0 → TorusMassAt C0 →
    ∃ C : ℝ, C0 ≤ C ∧ TorusGradientAt C

def InsertionDomainStatement : Prop :=
  ∀ L : SFLean.Full.Defs.Paths.Length, geometryValid (.torus L) → ∀ r w j
    (u : Jet (.torus L) j), 0 < r → orbitalValid (.torus L) w →
    u ∈ formDomain (.torus L) r j univ false →
    (∀ᵐ X ∂configLaw (.torus L) j, u.1 X ≠ 0 → 3/4 ≤ fiberMass (.torus L) r w X) →
      ∃ v ∈ formDomain (.torus L) r (j+1) univ false, insertionRelation r w u v

def NormalizedInsertionStatement : Prop :=
  InsertionDomainStatement → ∀ C : ℝ, 1 ≤ C → TorusMassAt C → TorusGradientAt C →
    TorusInsertionAt C

def NonzeroSectorsStatement : Prop :=
  ∀ q : Job, parametersValid (energyParameters q) → 1 ≤ q.alpha →
    ∀ C : ℝ, 1 ≤ C → TorusInsertionAt C →
      (4*C)*q.alpha^3/(density q)^2 ≤ 1/4 →
      SFLean.Full.Thermal.Energy.NonzeroSectorsStatement (energyParameters q)

def LowModesStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ L : SFLean.Full.Defs.Paths.Length, geometryValid (.torus L) →
    ∃ modes : Finset Point,
      SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 (.torus L) modes ∧
      c*size (.torus L) ≤ (modes.card : ℝ)

def PlaneWaveMapsStatement : Prop :=
  ∀ q : Job, parametersValid (energyParameters q) → ∀ j, 1 ≤ j → ∀ modes : Finset Point,
    SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 (energyParameters q).geometry modes →
    ∃ f : FrameData (energyParameters q).geometry j,
      f.frequencies = modes ∧ PlaneWaveInsertionStatement (energyParameters q) j f
        (SFLean.Full.W.THW051.torusOrbital (length q))

def PlaneWaveBoundStatement : Prop :=
  ∀ q : Job, parametersValid (energyParameters q) → ∀ j, 1 ≤ j →
    ∀ f : FrameData (energyParameters q).geometry j,
      SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 (energyParameters q).geometry f.frequencies →
      PlaneWaveInsertionStatement (energyParameters q) j f
        (SFLean.Full.W.THW051.torusOrbital (length q)) →
        FrameBoundStatement (energyParameters q) j f 16

def FrameEnergyStatement : Prop :=
  ∀ q : Job, parametersValid (energyParameters q) → 1 ≤ q.alpha →
    ∀ C : ℝ, 1 ≤ C → TorusInsertionAt C →
    (4*C)*q.alpha^3/(density q)^2 ≤ 1/4 →
    ∀ j, 1 ≤ j → j ≤ 2*q.N → ∀ f : FrameData (energyParameters q).geometry j,
      SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 (energyParameters q).geometry f.frequencies →
      PlaneWaveInsertionStatement (energyParameters q) j f
        (SFLean.Full.W.THW051.torusOrbital (length q)) →
        SFLean.Full.Thermal.Energy.FrameEnergyStatement (energyParameters q) j f (5*C)

/-- Jensen and the frame bound, only for the zero field needed by removal. -/
def FrameTraceStatement : Prop :=
  DistinguishedExpansionStatement → DistinguishedMinmaxStatement →
  ∀ q : Job, parametersValid (energyParameters q) →
    (∃ d : ThermalData (energyParameters q).geometry,
      MinmaxBasisStatement (energyParameters q) d) →
    HeatSummabilityStatement (energyParameters q) →
    ∀ n E v, DistinguishedBasis q n E v →
    ∀ (f : FrameData (energyParameters q).geometry (n+1)) Cins Cframe,
      0 < Cframe → FrameBoundStatement (energyParameters q) (n+1) f Cframe →
      SFLean.Full.Thermal.Energy.FrameEnergyStatement (energyParameters q) (n+1) f Cins →
      InsertionFrameTraceStatement (energyParameters q) (n+1) (fun _ => 0) f Cins Cframe

end SFLean.Full.Contrib.ARM
