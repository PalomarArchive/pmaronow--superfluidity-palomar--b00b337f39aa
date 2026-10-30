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

def EuclideanFieldPairingStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (hG : IsOpen G) (hzero : HFKA.euclideanZeroEnergy ι κ G) (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M) ,
    ∃ P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ] Operators.physicalSpace (euclideanFormDomain ι G),
      HFKA05.KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G) (euclideanKernel ι κ G V) P ∧ (∀ t, t ≤ 0 → P t = 1)

def EuclideanFieldCompositionStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (hG : IsOpen G) (hzero : HFKA.euclideanZeroEnergy ι κ G) (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M) 
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ] Operators.physicalSpace (euclideanFormDomain ι G)), HFKA05.KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G) (euclideanKernel ι κ G V) P →
    (∀ t, t ≤ 0 → P t = 1) → ∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)

def EuclideanFieldContinuityStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (hG : IsOpen G) (hzero : HFKA.euclideanZeroEnergy ι κ G) (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M) 
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ] Operators.physicalSpace (euclideanFormDomain ι G)), HFKA05.KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G) (euclideanKernel ι κ G V) P →
    (∀ t, t ≤ 0 → P t = 1) → ∀ g, Continuous (fun t : ℝ => P (max 0 t) g)

def EuclideanFieldSymmetryStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (hG : IsOpen G) (hzero : HFKA.euclideanZeroEnergy ι κ G) (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M) 
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ] Operators.physicalSpace (euclideanFormDomain ι G)), HFKA05.KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G) (euclideanKernel ι κ G V) P →
    (∀ t, t ≤ 0 → P t = 1) → ∀ t, 0 ≤ t → IsSelfAdjoint (P t)

def EuclideanFieldGrowthStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (hG : IsOpen G) (hzero : HFKA.euclideanZeroEnergy ι κ G) (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M) 
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ] Operators.physicalSpace (euclideanFormDomain ι G)), HFKA05.KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G) (euclideanKernel ι κ G V) P →
    (∀ t, t ≤ 0 → P t = 1) → ∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ Real.exp (M*t) * ‖g‖

def EuclideanFieldInsertionStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, |V x| ≤ M)
    (P₀ P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ] Operators.physicalSpace (euclideanFormDomain ι G)),
    HFKA05.KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G) (euclideanKernel ι κ G (fun _ => 0)) P₀ →
    HFKA05.HeatEvolutionStatement P₀ 0 → HFKA05.KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G) (euclideanKernel ι κ G V) P →
    HFKA05.HeatEvolutionStatement P M →
    let B := W.HFKA05.compressedPotential (euclideanLaw ι) V hV M hbound (euclideanFormDomain ι G)
    ∀ (g : Operators.physicalSpace (euclideanFormDomain ι G)) (t : ℝ), 0 < t →
      P₀ t g - P t g = (t : ℂ) •
        ∫ s, W.HFKA05.duhamelAverage P₀ P B g t s ∂Fix2.OP.timeLaw

end SFLean.Full.Contrib.UFK
