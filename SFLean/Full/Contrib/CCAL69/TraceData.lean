module

public import SFLean.Full.Contrib.CCAL.Kernels
public import SFLean.W.CCAL69.Projection
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CCAL69
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.CCAL69

def oldCarrier (g : Geometry) (r : ℝ) (n : ℕ) : Submodule ℂ (Scalar g (n+1)) :=
  ((SFLean.Full.W.ARM11.distinguishedSubmodule g r n).map
    (LinearMap.fst ℂ (Scalar g (n+1)) (Direction (n+1) → Scalar g (n+1)))).topologicalClosure

def oldSpectralData (p : Parameters) (n : ℕ) (W : Point → ℝ)
    (E : ℕ → ℝ) (v : ℕ → Jet p.geometry (n+1)) : Prop :=
  (∀ k, v k ∈ distinguishedDomain p.geometry (radius p) n) ∧
  (∀ k, minmaxOn (distinguishedDomain p.geometry (radius p) n) (fieldEnergy W) k =
    (E k : EReal)) ∧
  Orthonormal ℂ (fun k => (v k).1) ∧
  (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure =
    oldCarrier p.geometry (radius p) n ∧
  ∀ k, ∀ u ∈ distinguishedDomain p.geometry (radius p) n,
    formPair W u (v k) = (E k : ℂ) * inner ℂ u.1 (v k).1

def halfKernel (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (X Y : Config (n+1)) : ℝ :=
  h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y

def rawRow (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (X : Config (n+1)) : Scalar p.geometry (n+1) :=
  if hr : MemLp (fun Y => (halfKernel p h n W X Y : ℂ)) 2
      (configLaw p.geometry (n+1)) then hr.toLp _ else 0

def projectedRow (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (X : Config (n+1)) : Scalar p.geometry (n+1) :=
  oldProjection p.geometry n (rawRow p h n W X)

/-- Spectralization on the actual old-label invariant graph domain. -/
def OldLabelSpectrumStatement : Prop :=
  ∀ (p : Parameters), parametersValid p → ∀ h : HeatKernelData p.geometry,
    SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h →
    ∀ n W, boundedField W →
    (∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) →
    ∃ E v, oldSpectralData p n W E v

/-- Row regularity, real symmetry, positivity, and old-label covariance.
All representative identities are almost everywhere on the named laws. -/
def HalfKernelRowsStatement : Prop :=
  ∀ (p : Parameters), parametersValid p → ∀ h : HeatKernelData p.geometry,
    SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h →
    ∀ n W, boundedField W →
    (∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) →
    (∀ᵐ X ∂configLaw p.geometry (n+1),
      MemLp (fun Y => (halfKernel p h n W X Y : ℂ)) 2
        (configLaw p.geometry (n+1))) ∧
    (∀ᵐ X ∂configLaw p.geometry (n+1), ∀ᵐ Y ∂configLaw p.geometry (n+1),
      halfKernel p h n W X Y = halfKernel p h n W Y X) ∧
    (∀ᵐ X ∂configLaw p.geometry (n+1), ∀ᵐ Y ∂configLaw p.geometry (n+1),
      0 ≤ halfKernel p h n W X Y) ∧
    ∀ π : Equiv.Perm (Fin n), ∀ᵐ X ∂configLaw p.geometry (n+1),
      rawRow p h n W (oldConfig π X) =
        oldPullback p.geometry π⁻¹ (rawRow p h n W X)

/-- The projected half-time row belongs to the invariant carrier and acts on
each old-label weak eigenvector with its prescribed heat coefficient. -/
def ProjectedRowActionStatement : Prop :=
  ∀ (p : Parameters), parametersValid p → ∀ h : HeatKernelData p.geometry,
    SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h →
    ∀ n W, boundedField W → ∀ E v, oldSpectralData p n W E v →
    (∀ᵐ X ∂configLaw p.geometry (n+1),
      projectedRow p h n W X ∈ oldCarrier p.geometry (radius p) n) ∧
    ∀ k, ∀ᵐ X ∂configLaw p.geometry (n+1),
      inner ℂ (projectedRow p h n W X) (v k).1 =
        (Real.exp (-(p.T⁻¹/2)*E k) : ℂ) * (v k).1 X

end SFLean.Full.Contrib.CCAL69
