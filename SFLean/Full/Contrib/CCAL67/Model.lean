module

public import SFLean.Full.Contrib.CCAL.Kernels
public import SFLean.W.THW007.Core
public import SFLean.W.DEDUP01.ContainerGeometry

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CCAL67
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

/-- The full labelled graph closure in the Hilbert jet norm. -/
def labelledForm (g : Geometry) (r : ℝ) (j : ℕ) : Submodule ℂ (HilbertJet g j) :=
  (coreSubmodule g r j univ false).topologicalClosure.comap (jetEquiv g j).toLinearMap

def labelledEnergy (g : Geometry) (j : ℕ) (W : Point → ℝ)
    (u : HilbertJet g j) : ℝ := fieldEnergy W (jetEquiv g j u)

def labelledPair (g : Geometry) (j : ℕ) (W : Point → ℝ)
    (v u : HilbertJet g j) : ℂ := formPair W (jetEquiv g j v) (jetEquiv g j u)

/-- The heat operator of the specified labelled form, extended to the ambient scalar space. -/
def labelledHeat (g : Geometry) (r : ℝ) (j : ℕ) (W : Point → ℝ)
    (t : ℝ) : Scalar g j →L[ℂ] Scalar g j :=
  Operators.heatOperator (labelledForm g r j : Set (HilbertJet g j))
    (labelledEnergy g j W) (labelledPair g j W) t

def flatPotential (j : ℕ) (W : Point → ℝ) (Z : Operators.Ambient j) : ℝ :=
  -particleSum W ((SFLean.Full.W.DEDUP01.configAmbient j).symm Z)

/-- Unit diffusion and the negative particle field, on the actual open configuration set. -/
def rawKernel (U : Set SFLean.Full.Challenge.V2.Stiffness.Paths.R3)
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ) (X Y : Config j) : ℝ :=
  if ht : 0 < t then
    (BHYP.euclideanKernel (Direction j) (fun _ => 1)
      (Operators.containerAllowed j U r) (flatPotential j W) ⟨t, ht⟩
      (SFLean.Full.W.DEDUP01.configAmbient j X)
      (SFLean.Full.W.DEDUP01.configAmbient j Y)).re
  else 0

/-- The vacuum is normalized and absent positive sectors are represented by zero. -/
def containerHeat (U : Set SFLean.Full.Challenge.V2.Stiffness.Paths.R3) :
    HeatKernelData (.container (CCAL.pointEquiv ⁻¹' U)) where
  labelled r j W t X Y :=
    if j = 0 then 1 else
      if ∃ u ∈ formDomain (.container (CCAL.pointEquiv ⁻¹' U)) r j univ false,
          ‖u.1‖ = 1 then rawKernel U r j W t X Y else 0

end SFLean.Full.Contrib.CCAL67
