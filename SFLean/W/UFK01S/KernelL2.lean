module

public import SFLean.W.HFKA03.Kernels
public import SFLean.W.CCAL67.KernelBounds
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK01S

open SFLean.Full.Contrib.BHYP

/-- At positive time the literal killed kernel has finite square integral on
the named product law of a bounded Euclidean domain. -/
theorem zeroKernel_memLp (ι : Type) [Fintype ι] [DecidableEq ι]
    (G : Set (Euclidean ι)) (hG : IsOpen G) (hb : Bornology.IsBounded G)
    (t : Defs.Paths.Duration) :
    MemLp (fun z : Euclidean ι × Euclidean ι =>
      euclideanKernel ι (fun _ => 1) G (fun _ => 0) t z.1 z.2) 2
      ((euclideanLaw ι).prod (euclideanLaw ι)) := by
  let μ := euclideanLaw ι
  let : IsFiniteMeasureOnCompacts μ := by unfold μ euclideanLaw; infer_instance
  let : SigmaFinite μ := by unfold μ euclideanLaw; infer_instance
  let C : ℝ := ∏ _i : ι, Real.rpow (4 * Real.pi * 1 * t.val) (-1 / 2 : ℝ)
  have hfinite : (μ.prod μ) (G ×ˢ G) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hb.measure_lt_top.ne hb.measure_lt_top.ne
  have hmajor := memLp_indicator_const (μ := μ.prod μ) 2
    (hG.measurableSet.prod hG.measurableSet) C (Or.inr hfinite)
  apply hmajor.mono' (HFKA03.zeroKernel_measurable hG t).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  by_cases hz : z ∈ G ×ˢ G
  · rw [indicator_of_mem hz]
    exact (HFKA03.zeroKernel_norm_le hG t z.1 z.2).trans
      (CCAL67.gaussianDensity_le_prefactor ι (fun _ => 1) (by simp) t z.1 z.2)
  · rw [indicator_of_notMem hz]
    have hk : euclideanKernel ι (fun _ => 1) G (fun _ => 0) t z.1 z.2 = 0 := by
      by_cases hx : z.1 ∈ G
      · exact CCAL67.euclideanKernel_zero_right ι (fun _ => 1) G (fun _ => 0)
          t z.1 z.2 (fun hy => hz ⟨hx, hy⟩)
      · exact CCAL67.euclideanKernel_zero_left ι (fun _ => 1) G (fun _ => 0)
          t z.1 z.2 hx
    simp only [hk, norm_zero, le_refl]

end SFLean.Full.W.UFK01S
