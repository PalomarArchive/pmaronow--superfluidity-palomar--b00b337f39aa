module

public import SFLean.Full.Contrib.RESID4.Energy
public import SFLean.Full.Contrib.RESID4.KernelSeries
public import SFLean.W.RESID401.Restriction

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set

namespace SFLean.Full.Contrib.RESID5

/-- Exact scalar domain and value dictionaries suffice for heat transport on
any complete complex Hilbert space, with any finite derivative index. -/
def ScalarEnergyTransportStatement : Prop := RESID4.ScalarEnergyTransportStatement

/-- The form characterization determines heat on each weak eigenvector. -/
def WeakHeatActionStatement : Prop := RESID4.WeakEnergyActionStatement

/-- A general nuclear expansion theorem, with a named sigma-finite law. -/
def NuclearKernelStatement : Prop := RESID4.NuclearKernelStatement

/-- Restriction to any invariant isometric subspace, including any finite
permutation subgroup, preserves the full small-time form characterization. -/
def InvariantFormCompressionStatement : Prop :=
  ∀ (H K ι κ : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Fintype ι] [Fintype κ]
    (D : Set (Operators.FormJet H ι)) (E : Set (Operators.FormJet K κ))
    (q : Operators.FormJet H ι → ℝ) (v : Operators.FormJet K κ → ℝ)
    (P : ℝ → Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D) (M : ℝ)
    (e : Operators.physicalSpace E →ₗᵢ[ℂ] Operators.physicalSpace D),
    RESID301.FormEnergyFamily D q P M →
    (∀ t, 0 ≤ t → ∀ g, P t (e g) ∈ range e) →
    (∀ g : Operators.physicalSpace E,
      (∃ u ∈ D, Operators.scalar u = (e g : H)) ↔
        ∃ u ∈ E, Operators.scalar u = (g : K)) →
    (∀ u ∈ E, ∀ g : Operators.physicalSpace E, Operators.scalar u = (g : K) →
      ∃ w ∈ D, Operators.scalar w = (e g : H) ∧ q w = v u) →
    RESID301.FormEnergyFamily E v (fun t => SFLean.Full.W.RESID313.compress e (P t)) M

end SFLean.Full.Contrib.RESID5
