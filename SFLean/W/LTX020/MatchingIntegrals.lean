module

public import SFLean.W.LTX020.Fibers
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

/-! Fixed-fiber test integrals for the matching reference measures. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX020

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem continuous_joinRows (p : SlabParams) : Continuous (joinRows p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (Row p → RowPath p) × Time => fun i => z.1 i z.2)
  fun_prop

theorem measurable_reconstruct (p : SlabParams) (E : Exposed p)
    (π : Equiv.Perm (Row p)) : Measurable (reconstruct p E π) :=
  measurable_const.prodMk
    (measurable_const.prodMk (continuous_joinRows p).measurable) |>.prodMk measurable_const

theorem pairCheck_measurable (p : SlabParams) (E : Exposed p) :
    MeasurableSet {ω : Row p → RowPath p | pairCheck p E ω} := by
  have havoid (i k : Row p) :
      MeasurableSet {ω : Row p → RowPath p |
        ∀ t : Time, r p < torusDistance (side p) (ω i t) (ω k t)} := by
    let d : (Row p → RowPath p) → C(Time, ℝ) := fun ω =>
      ⟨fun t => torusDistance (side p) (ω i t) (ω k t), by
        unfold torusDistance
        fun_prop⟩
    have hd : Continuous d := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : (Row p → RowPath p) × Time =>
        torusDistance (side p) (z.1 i z.2) (z.1 k z.2))
      unfold torusDistance
      fun_prop
    convert ((ContinuousMap.isOpen_setOfPred_range_subset
      (isOpen_Ioi : IsOpen (Ioi (r p)))).preimage hd).measurableSet using 1
    ext ω
    simp [d, range_subset_iff]
  have heq : {ω : Row p → RowPath p | pairCheck p E ω} =
      ⋂ i ∈ rows p E, ⋂ k ∈ rows p E, ⋂ (_ : i < k),
        ⋂ (_ : cellDist p (anchor p E i) (anchor p E k) ≤ 123),
          {ω | ∀ t : Time, r p < torusDistance (side p) (ω i t) (ω k t)} := by
    ext ω
    simp only [pairCheck, pass, mem_ofPred_eq, mem_iInter]
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => havoid i k

theorem lintegral_matchingMeasure (p : SlabParams) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂matchingMeasure p E π) =
      if matchesFrozen p E π then
        ∫⁻ ω in {ω | pairCheck p E ω}, f (reconstruct p E π ω)
          ∂Measure.pi (referenceRow p E π)
      else 0 := by
  unfold matchingMeasure
  split_ifs
  · exact lintegral_map hf (measurable_reconstruct p E π)
  · exact lintegral_zero_measure f

theorem lintegral_matchingRaw (p : SlabParams) (E : Exposed p)
    (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂matchingRaw p E) =
      ∑ π : Equiv.Perm (Row p), if matchesFrozen p E π then
        ∫⁻ ω in {ω | pairCheck p E ω}, f (reconstruct p E π ω)
          ∂Measure.pi (referenceRow p E π)
      else 0 := by
  rw [matchingRaw, lintegral_sum_measure, tsum_fintype]
  exact Finset.sum_congr rfl fun π _ => lintegral_matchingMeasure p E π f hf

theorem lintegral_matchingRaw_joint (p : SlabParams) (E : Exposed p)
    (f : Exposed p × Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (E, z) ∂matchingRaw p E) =
      ∑ π : Equiv.Perm (Row p), if matchesFrozen p E π then
        ∫⁻ ω in {ω | pairCheck p E ω}, f (E, reconstruct p E π ω)
          ∂Measure.pi (referenceRow p E π)
      else 0 :=
  lintegral_matchingRaw p E _ (hf.comp measurable_prodMk_left)

end SFLean.Full.W.LTX020
