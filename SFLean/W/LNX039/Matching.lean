module

public import SFLean.W.LNX039.Kernels

@[expose] public section

noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LNX039
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem finite_rowKernel (p : Parameters) (E : Exposed p) (i j : Row p) :
    IsFiniteMeasure (rowKernel p E i j) := by
  letI := finite_bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)
  unfold rowKernel
  infer_instance

theorem measurable_rowKernel (p : Parameters) (i j : Row p) :
    Measurable (fun E => rowKernel p E i j) := by
  have hend : Measurable (fun E : Exposed p => (E.1.1 i, E.1.2 j)) :=
    ((measurable_pi_apply i).comp measurable_fst.fst).prodMk
      ((measurable_pi_apply j).comp measurable_fst.snd)
  have hm := (measurable_bridgeMeasure (delta p)).comp hend
  exact measurable_variable_restrict _ hm
    (fun E => finite_bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)) _ (measurable_permitted p i j)

theorem finite_referenceRow (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) : IsFiniteMeasure (referenceRow p E π i) := by
  classical
  unfold referenceRow
  split_ifs
  · exact finite_rowKernel p E i (π i)
  · infer_instance

theorem measurable_referenceRow (p : Parameters) (π : Equiv.Perm (Row p)) (i : Row p) :
    Measurable (fun E => referenceRow p E π i) := by
  classical
  exact (measurable_rowKernel p i (π i)).ite (measurable_rows_mem p i)
    (Measure.measurable_dirac.comp (measurable_frozenPath p i))

theorem measurable_reconstruct (p : Parameters) (π : Equiv.Perm (Row p)) :
    Measurable (fun z : Exposed p × (Row p → Path) => reconstruct p z.1 π z.2) := by
  have hj : Continuous (joinRows p) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (Row p → Path) × Time => fun i => z.1 i z.2)
    fun_prop
  exact (measurable_fst.fst.prodMk
    (measurable_const.prodMk (hj.measurable.comp measurable_snd))).prodMk
      measurable_fst.snd.snd.fst

theorem measurable_matchingMeasure (p : Parameters) (π : Equiv.Perm (Row p)) :
    Measurable (fun E => matchingMeasure p E π) := by
  classical
  have hm : Measurable (fun E => Measure.pi (referenceRow p E π)) :=
    measurable_finite_pi _ (fun i => measurable_referenceRow p π i)
      (fun E i => finite_referenceRow p E π i)
  have hf (E : Exposed p) : IsFiniteMeasure (Measure.pi (referenceRow p E π)) := by
    letI (i : Row p) := finite_referenceRow p E π i
    infer_instance
  have hr := measurable_variable_restrict _ hm hf _ (measurable_pairCheck p)
  have hrf (E : Exposed p) : IsFiniteMeasure
      ((Measure.pi (referenceRow p E π)).restrict {z | pairCheck p E z}) := by
    letI := hf E
    infer_instance
  have hmap := measurable_variable_map _ hr hrf _ (measurable_reconstruct p π)
  exact hmap.ite (measurable_matchesFrozen p π) measurable_const

theorem MatchingBorelStatement_holds : SFLean.Full.NCRI.Local.MatchingBorelStatement := by
  intro p _ A hA
  change Measurable (fun E => Measure.sum (matchingMeasure p E) A)
  simp_rw [Measure.sum_apply _ hA]
  exact Measurable.tsum fun π =>
    (Measure.measurable_coe hA).comp (measurable_matchingMeasure p π)

end SFLean.Full.W.LNX039
