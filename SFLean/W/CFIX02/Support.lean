module

public import SFLean.W.CCAL67.Forms
public import SFLean.W.THW018.ContainerDensity

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFIX02
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib
open SFLean.Full.W.THW007

def labelledCutoff (U : Set Point) (hg : geometryValid (.container U)) (r : ℝ) (j : ℕ)
    (f : Scalar (.container U) j) : Scalar (.container U) j :=
  ((Lp.memLp f).indicator (THW018.allowed_isOpen (.container U) hg r j).measurableSet).toLp
    ((allowed (.container U) r j univ).indicator f)

theorem labelledCutoff_rep (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (f : Scalar (.container U) j) :
    labelledCutoff U hg r j f =ᵐ[configLaw (.container U) j]
      (allowed (.container U) r j univ).indicator f :=
  MemLp.coeFn_toLp _

theorem labelledCutoff_mem (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (f : Scalar (.container U) j) :
    labelledCutoff U hg r j f ∈ Operators.physicalSpace
      (CCAL67.labelledForm (.container U) r j : Set (HilbertJet (.container U) j)) := by
  change labelledCutoff U hg r j f ∈ (Operators.physicalSpace
    (CCAL67.labelledForm (.container U) r j : Set (HilbertJet (.container U) j)) :
      Set (Scalar (.container U) j))
  rw [CCAL67.labelled_physical_carrier]
  apply THW018.container_labelled_density U hg r j
  filter_upwards [labelledCutoff_rep U hg r j f] with X hX
  intro hx
  rw [hX, indicator_of_notMem hx]

theorem labelledCutoff_inner_left (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (f v : Scalar (.container U) j)
    (hv : v ∈ Operators.physicalSpace
      (CCAL67.labelledForm (.container U) r j : Set (HilbertJet (.container U) j))) :
    inner ℂ (labelledCutoff U hg r j f) v = inner ℂ f v := by
  have hv' : v ∈ scalarCarrier (.container U) r j false := by
    change v ∈ (Operators.physicalSpace
      (CCAL67.labelledForm (.container U) r j : Set (HilbertJet (.container U) j)) :
        Set (Scalar (.container U) j)) at hv
    rwa [CCAL67.labelled_physical_carrier] at hv
  have hs := (THW018.scalarCarrier_subset_physicalScalar (.container U) hg r j false
    hv').1
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [labelledCutoff_rep U hg r j f, hs] with X hX hzero
  by_cases hx : X ∈ allowed (.container U) r j univ
  · rw [hX, indicator_of_mem hx]
  · simp only [hX, indicator_of_notMem hx, hzero hx, inner_zero_right]

theorem labelledCutoff_inner_right (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (f v : Scalar (.container U) j)
    (hv : v ∈ Operators.physicalSpace
      (CCAL67.labelledForm (.container U) r j : Set (HilbertJet (.container U) j))) :
    inner ℂ v (labelledCutoff U hg r j f) = inner ℂ v f := by
  rw [← inner_conj_symm (𝕜 := ℂ) v (labelledCutoff U hg r j f),
    labelledCutoff_inner_left U hg r j f v hv, inner_conj_symm]

end SFLean.Full.W.CFIX02
