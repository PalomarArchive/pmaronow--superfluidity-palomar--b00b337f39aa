module

public import SFLean.Full.Contrib.DEDUP12.TraceNodes
public import SFLean.W.DEDUP12.Spectral

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID222
open SFLean.Full.Thermal.Energy

def distinguishedCarrier (g : Geometry) (r : ℝ) (n : ℕ) :
    Submodule ℂ (Scalar g (n+1)) :=
  ((SFLean.Full.W.ARM11.distinguishedSubmodule g r n).map
    (LinearMap.fst ℂ (Scalar g (n+1)) (Direction (n+1) → Scalar g (n+1)))).topologicalClosure

def DistinguishedEigenfamily (p : Parameters) (n : ℕ) (W : Point → ℝ)
    (E : ℕ → ℝ) (v : ℕ → Jet p.geometry (n+1)) : Prop :=
  Orthonormal ℂ (fun k => (v k).1) ∧
  closure (Submodule.span ℂ (range (fun k => (v k).1)) :
    Set (Scalar p.geometry (n+1))) =
      closure (Prod.fst '' distinguishedDomain p.geometry (radius p) n) ∧
  Monotone E ∧
  ∀ k, v k ∈ distinguishedDomain p.geometry (radius p) n ∧
    ∀ u ∈ distinguishedDomain p.geometry (radius p) n,
      formPair W u (v k) = (E k : ℂ) * inner ℂ u.1 (v k).1

def oldLabelHalfKernel (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (X Y : Config (n+1)) : ℂ :=
  (((Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
    h.labelled (radius p) (n+1) W (p.T⁻¹/2) X
      (fun i => Y (SFLean.Full.W.ARM.fixZero n π i)) : ℝ) : ℂ)

def oldLabelSplitDiagonal (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (X : Config (n+1)) : ℝ :=
  (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
    splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X
      (fun i => X (SFLean.Full.W.ARM.fixZero n π i))

/-- Ordered weak eigenvectors on the old-label invariant form domain. -/
def DistinguishedBasisStatement : Prop :=
  ∀ p : Parameters, parametersValid p → ∀ n : ℕ, 1 ≤ n →
    (∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) →
    ∀ W, boundedField W → ∃ E v, DistinguishedEigenfamily p n W E v

/-- The averaged half-time rows lie in the distinguished carrier and have the
heat coefficients of each supplied complete weak eigenfamily. -/
def DistinguishedHalfRowActionStatement : Prop :=
  SUPT.ProductTraceStatement → ∀ p : Parameters, parametersValid p →
    ∀ h : HeatKernelData p.geometry,
      SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h →
      KernelPositivityStatement p.geometry h →
      ∀ n : ℕ, 1 ≤ n → ∀ W, boundedField W →
      ∀ E v, DistinguishedEigenfamily p n W E v →
      ∃ R : Config (n+1) → Scalar p.geometry (n+1),
        (∀ᵐ X ∂configLaw p.geometry (n+1),
          (R X : Config (n+1) → ℂ) =ᵐ[configLaw p.geometry (n+1)]
            oldLabelHalfKernel p h n W X) ∧
        (∀ᵐ X ∂configLaw p.geometry (n+1),
          R X ∈ distinguishedCarrier p.geometry (radius p) n) ∧
        ∀ k, ∀ᵐ X ∂configLaw p.geometry (n+1),
          inner ℂ (R X) (v k).1 =
            (Real.exp (-(p.T⁻¹/2)*E k) : ℂ) * (v k).1 X

/-- The normalized old-label split diagonal is the squared norm of its actual
averaged half-time row. This is a local convolution identity. -/
def DistinguishedHalfConvolutionStatement : Prop :=
  SUPT.ProductTraceStatement → ∀ p : Parameters, parametersValid p →
    ∀ h : HeatKernelData p.geometry,
      SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h →
      KernelPositivityStatement p.geometry h →
      ∀ n : ℕ, 1 ≤ n → ∀ W, boundedField W →
      ∀ R : Config (n+1) → Scalar p.geometry (n+1),
        (∀ᵐ X ∂configLaw p.geometry (n+1),
          (R X : Config (n+1) → ℂ) =ᵐ[configLaw p.geometry (n+1)]
            oldLabelHalfKernel p h n W X) →
        ∀ᵐ X ∂configLaw p.geometry (n+1),
          oldLabelSplitDiagonal p h n W X = ‖R X‖ ^ 2

end SFLean.Full.Contrib.RESID222
