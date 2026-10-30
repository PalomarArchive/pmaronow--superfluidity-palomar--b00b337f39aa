module

public import SFLean.Full.Contrib.RESID301.Energy
public import SFLean.Full.Contrib.RESID313.Energy

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID4

/-- Scalar coordinate changes transport the energy characterization once the
exact scalar domain and value dictionaries have been supplied. -/
def ScalarEnergyTransportStatement : Prop :=
  ∀ (X ι H : Type) [MeasurableSpace X] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X) (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))
    (q : Operators.FormJet (Lp ℂ 2 μ) ι → ℝ)
    (k : Defs.Paths.Duration → X → X → ℂ) (M : ℝ)
    (E : Set H) (v : H → ℝ) (e : H ≃ₗᵢ[ℂ] Operators.physicalSpace D),
    (∀ f : H, (∃ u ∈ D, Operators.scalar u = (e f : Lp ℂ 2 μ)) ↔ f ∈ E) →
    (∀ f ∈ E, ∃ u ∈ D, Operators.scalar u = (e f : Lp ℂ 2 μ) ∧ q u = v f) →
    BHYP.KernelEnergyStatement μ D q k M →
    ∃ P : ℝ → H →L[ℂ] H, RESID313.EnergyFamily E v P M ∧
      ∀ t (ht : 0 < t) (f g : H),
        Integrable (BHYP.kernelPair μ (k ⟨t, ht⟩) (e f) (e g)) (μ.prod μ) ∧
        inner ℂ g (P t f) =
          ∫ z, BHYP.kernelPair μ (k ⟨t, ht⟩) (e f) (e g) z ∂(μ.prod μ)

/-- The energy characterization fixes heat on every weak eigenvector, on an
arbitrary closed scalar image. No trace or native coordinate model is needed. -/
def WeakEnergyActionStatement : Prop :=
  ∀ (H ι : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype ι]
    (D : Set (Operators.FormJet H ι)) (q : Operators.FormJet H ι → ℝ)
    (b : Operators.FormJet H ι → Operators.FormJet H ι → ℂ)
    (P : ℝ → Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D) (M : ℝ),
    (∃ Q : Submodule ℂ (Operators.FormJet H ι), (Q : Set _) = D) →
    Operators.FormPairLaws D b q → RESID301.FormEnergyFamily D q P M →
    ∀ u ∈ D, ∀ e : ℝ,
    (∀ v ∈ D, b v u = (e : ℂ) * inner ℂ (Operators.scalar v) (Operators.scalar u)) →
    ∀ f : Operators.physicalSpace D, Operators.scalar u = (f : H) →
    ∀ t : ℝ, 0 ≤ t → P t f = (Real.exp (-t*e) : ℂ) • f

end SFLean.Full.Contrib.RESID4
