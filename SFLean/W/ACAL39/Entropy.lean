module

public import SFLean.W.THX002.StateEntropy
public import SFLean.W.ENW011.Resolution
public import SFLean.W.ENW027.PositiveSpectralResolution
public import SFLean.W.ENW028.SpectralEntropyTrace
public import SFLean.W.ENW010.Reconstruction

@[expose] public section

noncomputable section

namespace SFLean.Full.W.ACAL39

open SFLean.Full.Thermal.Energy

theorem entropy_eq_of_adjoint_products {g : Geometry} {j : ℕ}
    {σ τ : State g j} (hσ : spectralStateValid σ) (hτ : spectralStateValid τ)
    (hfσ : finiteEntropy σ) (hfτ : finiteEntropy τ)
    (B : Scalar g j →L[ℂ] Scalar g j)
    (hσB : THX002.stateOperator σ = B ∘L B.adjoint)
    (hτB : THX002.stateOperator τ = B.adjoint ∘L B) :
    entropy σ = entropy τ := by
  let a := OAI.HardSphere.Density.basis (Scalar g j)
  have hDσ := THX002.stateOperator_density hσ a
  have hDτ := THX002.stateOperator_density hτ a
  have hSτ := THX002.stateOperator_finiteEntropy hτ hfτ a
  rw [hσB] at hDσ
  rw [hτB] at hDτ hSτ
  have h := SFLean.Full.Entropy.bbStar_entropy a a
    (ENW027.PositiveSpectralResolutionStatement_holds a)
    (ENW028.SpectralEntropyTraceStatement_holds a)
    ENW011.BBStarResolutionStatement_holds
    (ENW010.SpectralEntropyReconstructionStatement_holds a) B hDτ hDσ hSτ
  rw [← hσB, ← hτB, THX002.stateOperator_entropy hσ hfσ a,
    THX002.stateOperator_entropy hτ hfτ a] at h
  exact h.2

end SFLean.Full.W.ACAL39
