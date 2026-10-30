module

public import SFLean.Full.Defs.Paths.SupportNodes
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH022

open SFLean.Full.Defs.Paths

theorem gaussianReal_open_pos {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < ProbabilityTheory.gaussianReal 0 1 U := by
  have hpos : 0 < (MeasureTheory.volume : Measure ℝ) U := hU.measure_pos _ hne
  exact pos_iff_ne_zero.mpr fun hzero =>
    hpos.ne' ((ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (by norm_num)) hzero)

theorem noiseLaw_open_pos {U : Set Noise} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < noiseLaw U := by
  classical
  obtain ⟨ω, hω⟩ := hne
  obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.mp hU ω hω
  apply lt_of_lt_of_le _ (measure_mono hsub)
  change 0 < (Measure.infinitePi (fun _ : Index => ProbabilityTheory.gaussianReal 0 1))
    ((s : Set Index).pi u)
  rw [Measure.infinitePi_pi _ (fun i hi => (hu i hi).1.measurableSet)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi =>
    (gaussianReal_open_pos (hu i hi).1 ⟨ω i, (hu i hi).2⟩).ne')

theorem SeriesHeadSmallStatement_holds :
    SFLean.Full.Defs.Paths.SeriesHeadSmallStatement := by
  intro m ε hε
  have hc : Continuous (seriesHead m) := by
    unfold seriesHead level
    fun_prop
  apply noiseLaw_open_pos (isOpen_lt hc.norm continuous_const)
  refine ⟨0, ?_⟩
  simpa [seriesHead, level] using hε

end SFLean.Full.W.PATH022
