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

def EuclideanZeroPairingStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)) (hG : IsOpen G) (hb : Bornology.IsBounded G) ,
    ∃ P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ] Operators.physicalSpace (euclideanFormDomain ι G),
      HFKA05.KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G) (euclideanKernel ι (fun _ => 1) G (fun _ => 0)) P ∧ (∀ t, t ≤ 0 → P t = 1)

def EuclideanZeroCompositionStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)) (hG : IsOpen G) (hb : Bornology.IsBounded G) 
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ] Operators.physicalSpace (euclideanFormDomain ι G)), HFKA05.KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G) (euclideanKernel ι (fun _ => 1) G (fun _ => 0)) P →
    (∀ t, t ≤ 0 → P t = 1) → ∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)

def EuclideanZeroContinuityStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)) (hG : IsOpen G) (hb : Bornology.IsBounded G) 
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ] Operators.physicalSpace (euclideanFormDomain ι G)), HFKA05.KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G) (euclideanKernel ι (fun _ => 1) G (fun _ => 0)) P →
    (∀ t, t ≤ 0 → P t = 1) → ∀ g, Continuous (fun t : ℝ => P (max 0 t) g)

def EuclideanZeroSymmetryStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)) (hG : IsOpen G) (hb : Bornology.IsBounded G) 
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ] Operators.physicalSpace (euclideanFormDomain ι G)), HFKA05.KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G) (euclideanKernel ι (fun _ => 1) G (fun _ => 0)) P →
    (∀ t, t ≤ 0 → P t = 1) → ∀ t, 0 ≤ t → IsSelfAdjoint (P t)

def EuclideanZeroGrowthStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)) (hG : IsOpen G) (hb : Bornology.IsBounded G) 
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ] Operators.physicalSpace (euclideanFormDomain ι G)), HFKA05.KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G) (euclideanKernel ι (fun _ => 1) G (fun _ => 0)) P →
    (∀ t, t ≤ 0 → P t = 1) → ∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ Real.exp (0*t) * ‖g‖

end SFLean.Full.Contrib.UFK
