module

public import SFLean.Full.Contrib.UFK.PeriodicFieldLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace SFLean.Full.Contrib.UFK19

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05

def PeriodicFieldSemigroupResidualStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (G : Set (Periodic ι L)) (V : Periodic ι L → ℝ)
    (P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      Operators.physicalSpace (periodicFormDomain ι L G)),
    KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G)
      (periodicKernel ι L κ G V) P →
    (∀ t, t ≤ 0 → P t = 1) →
    ∀ s t, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t)

def PeriodicFieldContinuityAtZeroResidualStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (G : Set (Periodic ι L)) (V : Periodic ι L → ℝ)
    (P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      Operators.physicalSpace (periodicFormDomain ι L G)),
    KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G)
      (periodicKernel ι L κ G V) P →
    (∀ t, t ≤ 0 → P t = 1) →
    ∀ g, Tendsto (fun t : ℝ => P (max 0 t) g) (𝓝 0) (𝓝 g)

def PeriodicFieldGrowthResidualStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (G : Set (Periodic ι L)) (V : Periodic ι L → ℝ) (M : ℝ)
    (P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      Operators.physicalSpace (periodicFormDomain ι L G)),
    KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G)
      (periodicKernel ι L κ G V) P →
    (∀ t, t ≤ 0 → P t = 1) →
    ∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ Real.exp (M * t) * ‖g‖

end SFLean.Full.Contrib.UFK19
