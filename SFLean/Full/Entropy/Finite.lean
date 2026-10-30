module

public import SFLean.Full.Entropy.Vendor.MatrixDPI

@[expose] public section

namespace SFLean.Full.Entropy
noncomputable section
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-- The exact full-rank trace-dual monotonicity proved by the OpenAI donor. -/
def FiniteTraceDualDPIStatement (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] : Prop :=
  ∀ (φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ)
    (A B : Matrix m m ℂ) (a b : Matrix n n ℂ),
    A.PosDef → B.PosDef → a.PosDef → b.PosDef →
    (∀ X, (A * φ X).trace = (a * X).trace) →
    (∀ X, (B * φ X).trace = (b * X).trace) →
    (a * (CFC.log a - CFC.log b)).trace.re ≤ (A * (CFC.log A - CFC.log B)).trace.re

theorem finite_trace_dual_dpi (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] : FiniteTraceDualDPIStatement m n := by
  intro φ A B a b hA hB ha hb hdualA hdualB
  exact Vendor.QuantumSSA.relative_entropy_mono_posDef φ hA hB ha hb hdualA hdualB

end
end SFLean.Full.Entropy
