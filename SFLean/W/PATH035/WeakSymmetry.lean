module

public import SFLean.Full.Winding.ScalingNodes
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.W.PATH035
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem WeakSymmetryStatement_holds : WeakSymmetryStatement := by
  intro ν νInf hν hInf hsym hconv
  let := hInf
  let (k : ℕ) := hν k
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : BoundedContinuousFunction R3 ℝ :=
    f.compContinuous ⟨fun x => -x, continuous_neg⟩
  have heq (k : ℕ) : (∫ x, g x ∂ν k) = ∫ x, f x ∂ν k := by
    calc
      _ = ∫ x, f x ∂(ν k).map (fun x => -x) :=
        (integral_map measurable_neg.aemeasurable f.continuous.aestronglyMeasurable).symm
      _ = _ := by rw [hsym k]
  have ht : Tendsto (fun k => ∫ x, f x ∂ν k) atTop (𝓝 (∫ x, g x ∂νInf)) := by
    simpa only [heq] using hconv g
  rw [integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique ht (hconv f)

end SFLean.Full.W.PATH035
