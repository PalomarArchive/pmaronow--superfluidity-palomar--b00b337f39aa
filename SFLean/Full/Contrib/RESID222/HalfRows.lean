module

public import SFLean.Full.Contrib.RESID222.TraceNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID222
open SFLean.Full.Thermal.Energy

/-- Square-integrable labelled half-time rows, with the transposed column law
for each old-label permutation. Both equalities are almost everywhere. -/
def LabelledHalfRowsStatement : Prop :=
  SUPT.ProductTraceStatement → ∀ p : Parameters, parametersValid p →
    ∀ h : HeatKernelData p.geometry,
      SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h →
      KernelPositivityStatement p.geometry h →
      ∀ n : ℕ, 1 ≤ n → ∀ W, boundedField W →
      ∃ K : Config (n+1) → Scalar p.geometry (n+1),
        (∀ᵐ X ∂configLaw p.geometry (n+1),
          (K X : Config (n+1) → ℂ) =ᵐ[configLaw p.geometry (n+1)]
            fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ)) ∧
        ∀ π : Equiv.Perm (Fin n), ∀ᵐ X ∂configLaw p.geometry (n+1),
          (fun Z => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) Z
            (fun i => X (SFLean.Full.W.ARM.fixZero n π i)) : ℂ))
            =ᵐ[configLaw p.geometry (n+1)]
            (SFLean.Full.W.THW079.permutationCLM p.geometry
              (SFLean.Full.W.ARM.fixZero n π⁻¹) (K X) : Config (n+1) → ℂ)

end SFLean.Full.Contrib.RESID222
