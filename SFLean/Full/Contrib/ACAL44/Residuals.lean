module

public import SFLean.Full.Contrib.ACAL.Quantum

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.Contrib.ACAL44

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Form-domain columns of the normalized, boundedly weighted Gibbs square root. -/
def HalfKernelColumnsStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    ∀ F : Config p.N → ℝ, Measurable F → symmetricReal p.N F →
    (range F).Finite → (∃ M : ℝ, ∀ X, |F X| ≤ M) →
    Integrable (fun X => Real.exp (2 * F X)) (equilibriumLaw p d) →
    0 < tiltMoment p d F →
    ∃ v : Config p.N → Jet p.geometry p.N,
      MemLp v 2 (configLaw p.geometry p.N) ∧
      AEStronglyMeasurable (fun ZX : Config p.N × Config p.N => (v ZX.1).1 ZX.2)
        ((configLaw p.geometry p.N).prod (configLaw p.geometry p.N)) ∧
      (∀ᵐ Z ∂configLaw p.geometry p.N,
        v Z ∈ formDomain p.geometry (radius p) p.N univ true) ∧
      (∫ Z, ‖(v Z).1‖ ^ 2 ∂configLaw p.geometry p.N) = 1 ∧
      ∀ᵐ X ∂configLaw p.geometry p.N, ∀ᵐ Z ∂configLaw p.geometry p.N,
        (v Z).1 X = (Real.exp (F Z) : ℂ) *
          halfKernel (gibbs p d p.N (fun _ => 0)) X Z /
          (Real.sqrt (tiltMoment p d F) : ℂ)

/-- The covariance of a square-integrable family of physical jets has finite energy. -/
def CovarianceKineticStatement : Prop :=
  ∀ (g : Geometry), geometryValid g → ∀ (r : ℝ) (j : ℕ)
    (v : Config j → Jet g j), MemLp v 2 (configLaw g j) →
    (∀ᵐ Z ∂configLaw g j, v Z ∈ formDomain g r j univ true) →
    ∀ τ : State g j, stateValid r univ τ →
    (∀ u w : Scalar g j, statePair τ u w =
      ∫ Z, inner ℂ u (v Z).1 * inner ℂ (v Z).1 w ∂configLaw g j) →
      finiteKinetic τ

/-- The matrix elements of a covariance determine its almost-everywhere integral kernel. -/
def CovarianceKernelStatement : Prop :=
  ∀ (g : Geometry) (r : ℝ) (j : ℕ) (v : Config j → Jet g j),
    MemLp v 2 (configLaw g j) →
    AEStronglyMeasurable (fun ZX : Config j × Config j => (v ZX.1).1 ZX.2)
      ((configLaw g j).prod (configLaw g j)) →
    ∀ τ : State g j, stateValid r univ τ →
    (∀ u w : Scalar g j, statePair τ u w =
      ∫ Z, inner ℂ u (v Z).1 * inner ℂ (v Z).1 w ∂configLaw g j) →
      ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
        Integrable (fun Z => (v Z).1 X * star ((v Z).1 Y)) (configLaw g j) ∧
        stateKernel τ X Y = ∫ Z, (v Z).1 X * star ((v Z).1 Y) ∂configLaw g j

end SFLean.Full.Contrib.ACAL44
