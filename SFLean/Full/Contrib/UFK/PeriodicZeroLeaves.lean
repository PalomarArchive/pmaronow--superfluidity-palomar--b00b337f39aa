module

public import SFLean.Full.Contrib.HFKA02.Nodes
public import SFLean.Full.Contrib.HFKA05.Duhamel
public import SFLean.Full.Contrib.HFKA06.Residuals

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.UFK
open BHYP

def PeriodicZeroPairingStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G) ,
    ∃ P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ] Operators.physicalSpace (periodicFormDomain ι L G),
      HFKA05.KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P ∧ (∀ t, t ≤ 0 → P t = 1)

def PeriodicZeroCompositionStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G) 
    (P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ] Operators.physicalSpace (periodicFormDomain ι L G)), HFKA05.KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P →
    (∀ t, t ≤ 0 → P t = 1) → ∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)

def PeriodicZeroContinuityStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G) 
    (P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ] Operators.physicalSpace (periodicFormDomain ι L G)), HFKA05.KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P →
    (∀ t, t ≤ 0 → P t = 1) → ∀ g, Continuous (fun t : ℝ => P (max 0 t) g)

def PeriodicZeroSymmetryStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G) 
    (P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ] Operators.physicalSpace (periodicFormDomain ι L G)), HFKA05.KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P →
    (∀ t, t ≤ 0 → P t = 1) → ∀ t, 0 ≤ t → IsSelfAdjoint (P t)

def PeriodicZeroGrowthStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G) 
    (P : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ] Operators.physicalSpace (periodicFormDomain ι L G)), HFKA05.KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P →
    (∀ t, t ≤ 0 → P t = 1) → ∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ Real.exp (0*t) * ‖g‖

end SFLean.Full.Contrib.UFK
