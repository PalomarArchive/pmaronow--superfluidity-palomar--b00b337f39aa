module

public import SFLean.Full.Defs.Paths.SupportNodes
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH022

open SFLean.Full.Defs.Paths

theorem measurable_seriesTail (m : ℕ) : Measurable (seriesTail m) := by
  exact Measurable.tsum fun n =>
    (by unfold level; fun_prop : Continuous (level (n + m))).measurable

theorem SeriesTailControlStatement_holds :
    SFLean.Full.Defs.Paths.SeriesTailControlStatement := by
  intro _ ε hε
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have hconv : TendstoInMeasure noiseLaw seriesTail atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae_of_measurable_edist
      (fun m => (measurable_seriesTail m).edist measurable_const)
      (ae_of_all _ fun ω => tendsto_sum_nat_add (fun n => level n ω))
  have hbad : Tendsto (fun m => noiseLaw {ω | ε ≤ ‖seriesTail m ω‖}) atTop (𝓝 0) := by
    simpa using (tendstoInMeasure_iff_norm.mp hconv ε hε)
  obtain ⟨m, hm⟩ :=
    (hbad.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1/2))).exists
  refine ⟨m, ?_⟩
  have hmeas : MeasurableSet {ω | ε ≤ ‖seriesTail m ω‖} :=
    measurableSet_le measurable_const (measurable_seriesTail m).norm
  have hcompl : noiseLaw {ω | ‖seriesTail m ω‖ < ε} =
      1 - noiseLaw {ω | ε ≤ ‖seriesTail m ω‖} := by
    simpa only [Set.compl_ofPred, not_le] using prob_compl_eq_one_sub hmeas
  rw [hcompl]
  calc
    (1/2 : ℝ≥0∞) = 1 - 1/2 := by norm_num
    _ ≤ 1 - noiseLaw {ω | ε ≤ ‖seriesTail m ω‖} := tsub_le_tsub_left hm.le 1

end SFLean.Full.W.PATH022
