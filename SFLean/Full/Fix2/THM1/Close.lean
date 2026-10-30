module

public import SFLean.Full.Fix2.THM1.Penalty

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.THM1
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def CloseComparisonStatementV2 : Prop :=
  ∃ C0 : ℝ, 0 < C0 ∧ ∀ (p : Parameters) (b : ℝ),
    parametersValid p → 0 < scale p b → CloseComparisonStatement p b C0

def CloseGradientStatementV2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : Parameters) (b : ℝ),
    parametersValid p → 0 < scale p b → scale p b < 1/2 → CloseGradientStatement p b C

/-- The scalar absorption and the size of the tilted-mean constant are explicit. -/
def CloseTiltExpectationStatementV2 (p : Parameters) (d : ThermalData p.geometry)
    (b a C Cgrad C0 B : ℝ) : Prop :=
  spatialRegime p b → GibbsCertificationStatementV2 p d →
    IsProbabilityMeasure (equilibriumLaw p d) → 0 < a → 0 < C → 0 < C0 →
    0 < Cgrad → 0 < B → 2*C/a ≤ B →
    2*(Cgrad+1) ≤ a*p.alpha*b⁻¹^3 →
    LocalPenaltyStatement p d b a C → DiagonalTiltStatement p d →
    CloseComparisonStatement p b C0 → CloseGradientStatement p b Cgrad →
    CloseTiltExpectationStatement p d b B

/-- B is a tilted-mean constant; its moment exponent is 2*B. -/
def CloseMomentAtStatementV2 (p : Parameters) (d : ThermalData p.geometry)
    (b B : ℝ) (A : Finset Site) : Prop :=
  Integrable (fun X => Real.exp (2*scale p b*closeEnlargement p.geometry A (scale p b) X))
    (equilibriumLaw p d) ∧
  0 < (∫ X, Real.exp (2*scale p b*closeEnlargement p.geometry A (scale p b) X)
    ∂equilibriumLaw p d) ∧
  CloseMomentStatement p d b (2*B) A

def CloseMomentStatementV2 (p : Parameters) (d : ThermalData p.geometry)
    (b B : ℝ) (A : Finset Site) : Prop :=
  parametersValid p → IsProbabilityMeasure (equilibriumLaw p d) →
    sitesValid p.geometry A → 0 < scale p b →
    multiplierValid p.geometry p.N (closeEnlargement p.geometry A (scale p b)) →
    CloseTiltExpectationStatement p d b B → CloseMomentAtStatementV2 p d b B A

theorem closeTail_from_moment_v2 (p : Parameters) (d : ThermalData p.geometry)
    (A : Finset Site) (theta b B C0 : ℝ) (hp : parametersValid p)
    (hb : 0 < b) (hC0 : 0 < C0) (hsmall : (2*B)*b^3 ≤ theta/C0)
    (hgeom : CloseComparisonStatement p b C0) (hA : sitesValid p.geometry A)
    (hQ : Measurable (closeEnlargement (j:=p.N) p.geometry A (scale p b)))
    (hM : CloseMomentAtStatementV2 p d b B A) : closeTail p d theta b C0⁻¹ A :=
  closeTail_from_moment p d A theta b (2*B) C0 hp.2.2.2.2 hb hC0 hsmall hgeom hA hQ hM.2.2

theorem scale_pos_v2 (p : Parameters) (b : ℝ) (hp : parametersValid p) (hb : 0 < b) :
    0 < scale p b := mul_pos hb (Real.rpow_pos_of_pos hp.2.2.2.2 _)

theorem closeMoment_empty_v2 (p : Parameters) (d : ThermalData p.geometry) (b B : ℝ)
    (hprob : IsProbabilityMeasure (equilibriumLaw p d)) : CloseMomentAtStatementV2 p d b B ∅ := by
  have : IsProbabilityMeasure (equilibriumLaw p d) := hprob
  refine ⟨?_, ?_, ?_⟩
  · simp [closeEnlargement]
  · simp [closeEnlargement]
  · simp [CloseMomentStatement, exponentialMoment, closeEnlargement]

end SFLean.Full.Fix2.THM1
