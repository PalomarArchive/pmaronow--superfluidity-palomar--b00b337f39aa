module

public import SFLean.Full.Contrib.ACAL.Quantum

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.ACAL38

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Transfer the finite energy of a multiplied ensemble to a spectral state
whose kernel is the normalized covariance of that ensemble. -/
def MultiplierKernelTraceBoundStatement : Prop :=
  ∀ (g : Geometry), geometryValid g → ∀ (r : ℝ) (j : ℕ) (ρ σ : State g j),
    stateValid r univ ρ → stateValid r univ σ →
    ∀ (G : Config j → ℝ) (hG : multiplierValid g j G),
      Summable (fun k => ρ.weight k * kinetic (SFLean.Full.W.THW076.expOnJet hG (ρ.vector k))) →
      ∀ Z : ℝ, 0 < Z →
      (∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
        stateKernel σ X Y = (Real.exp (G X) : ℂ) * stateKernel ρ X Y *
          (Real.exp (G Y) : ℂ) / (Z : ℂ)) →
      ∀ s : Finset ℕ, (∑ k ∈ s, σ.weight k * kinetic (σ.vector k)) ≤
        (∑' k, ρ.weight k * kinetic (SFLean.Full.W.THW076.expOnJet hG (ρ.vector k))) / Z

/-- A bounded scalar insertion between two kernels of the positive square root
controls every finite kinetic trace by the kinetic trace of the original state. -/
def HalfKernelSandwichTraceBoundStatement : Prop :=
  ∀ (g : Geometry), geometryValid g → ∀ (r : ℝ) (j : ℕ) (ρ τ : State g j),
    stateValid r univ ρ → finiteKinetic ρ → stateValid r univ τ →
    ∀ A B : Scalar g j →L[ℂ] Scalar g j,
      B.IsPositive → B.comp B = A →
      (∀ u v, inner ℂ u (A v) = statePair ρ u v) →
      (∀ u v : Scalar g j,
        Integrable (fun Q : Config j × Config j => star (u Q.1) *
          halfKernel ρ Q.1 Q.2 * v Q.2) ((configLaw g j).prod (configLaw g j)) ∧
        inner ℂ u (B v) = ∫ Q : Config j × Config j,
          star (u Q.1) * halfKernel ρ Q.1 Q.2 * v Q.2
            ∂((configLaw g j).prod (configLaw g j))) →
      ∀ (G : Config j → ℝ) (M Z : ℝ), Measurable G → (∀ X, G X ≤ M) → 0 < Z →
      (∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
        Integrable (fun V => halfKernel ρ X V * (Real.exp (2*G V) : ℂ) *
          halfKernel ρ V Y) (configLaw g j) ∧
        stateKernel τ X Y = (∫ V, halfKernel ρ X V * (Real.exp (2*G V) : ℂ) *
          halfKernel ρ V Y ∂configLaw g j) / (Z : ℂ)) →
      ∀ s : Finset ℕ, (∑ k ∈ s, τ.weight k * kinetic (τ.vector k)) ≤
        (Real.exp (2*M) / Z) * stateKinetic ρ

end SFLean.Full.Contrib.ACAL38
