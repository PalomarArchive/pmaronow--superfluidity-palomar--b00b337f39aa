module

public import SFLean.Full.Fix2.LTOR.ThermalDictionary
public import OAI.Analysis.HardSphere.Allocation.TargetSupply
public import OAI.Analysis.HardSphere.PathBounds.VisitCounts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO013
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem trialLaw_probability (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (i : Row p) (u : R3) : IsProbabilityMeasure (trialLawV2 p s v i u) := by
  unfold trialLawV2 normalizedHalfBridge normalizedEuclideanBridge independentNoise noiseLaw
  infer_instance

theorem targetBox_mass (p : SlabParams) (v w : Cell p) :
    euclideanLebesgue (targetBoxV2 p v w) = 1 := by
  rw [euclideanLebesgue, OrthonormalBasis.addHaar_eq_volume]
  have hs : targetBoxV2 p v w = WithLp.ofLp ⁻¹'
      (univ.pi (fun c : Fin 3 =>
        Ico (targetCenterV2 p v w c - 1/2) (targetCenterV2 p v w c + 1/2))) := by
    ext x
    simp [targetBoxV2]
  rw [hs, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet]
  simp [MeasureTheory.volume_pi, Measure.pi_pi, Real.volume_Ico]
  norm_num

theorem good_mass_of_failure {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (μ : Measure U) [IsProbabilityMeasure μ] (P : U → Measure X) (hP : Measurable P)
    (hp : ∀ u, IsProbabilityMeasure (P u)) (S : Set X) (hS : MeasurableSet S)
    (hf : (∫⁻ u, P u Sᶜ ∂μ) ≤ ENNReal.ofReal (1/1000 : ℝ)) :
    ENNReal.ofReal (0.99 : ℝ) ≤ μ {u | ENNReal.ofReal (0.9 : ℝ) ≤ P u S} := by
  let κ : ProbabilityTheory.Kernel U X := ⟨P, hP⟩
  let : ProbabilityTheory.IsMarkovKernel κ := ⟨hp⟩
  simpa only [κ, ProbabilityTheory.Kernel.coe_mk,
    show (99/100 : ℝ) = 0.99 by norm_num,
    show (9/10 : ℝ) = 0.9 by norm_num] using
    OAI.HardSphere.Comparison.good_target_mass_of_failure μ κ S hS hf

theorem trialLaw_measurable (hb : TrialBorelStatementV2) (p : SlabParams)
    (hp : standing p) (s : SlabSample p) (v : Cell p) (i : Row p) :
    Measurable (trialLawV2 p s v i) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hm : Measurable (fun u : R3 => (s, u)) := measurable_const.prodMk measurable_id
  have h := ((hb p hp v i).2 A hA).comp hm
  change Measurable (fun u : R3 => trialLawV2 p s v i u A) at h
  exact h

theorem trialSuccess_measurable (hb : TrialBorelStatementV2) (p : SlabParams)
    (hp : standing p) (s : SlabSample p) (v : Cell p) (i : Row p) :
    MeasurableSet {ω | trialSuccess p s v i ω} := by
  have hm : Measurable (fun ω : RowPath p => (s, ω)) := measurable_const.prodMk measurable_id
  have h := (hb p hp v i).1.preimage hm
  change MeasurableSet {ω : RowPath p | trialSuccess p s v i ω} at h
  exact h

theorem good_target_of_small_failure (hb : TrialBorelStatementV2)
    (p : SlabParams) (hp : standing p) (s : SlabSample p) (v : Cell p)
    (i : Row p) (w : Cell p)
    (hf : (∫⁻ u in targetBoxV2 p v w,
      (trialLawV2 p s v i u) {ω | ¬ trialSuccess p s v i ω} ∂euclideanLebesgue) ≤
        ENNReal.ofReal (1/1000 : ℝ)) :
    ENNReal.ofReal (0.99 : ℝ) ≤ (euclideanLebesgue.restrict (targetBoxV2 p v w))
      {u | ENNReal.ofReal (0.9 : ℝ) ≤
        (trialLawV2 p s v i u) {ω | trialSuccess p s v i ω}} := by
  let : IsProbabilityMeasure (euclideanLebesgue.restrict (targetBoxV2 p v w)) :=
    ⟨by simp [targetBox_mass]⟩
  exact good_mass_of_failure _ (trialLawV2 p s v i)
    (trialLaw_measurable hb p hp s v i) (trialLaw_probability p s v i)
    _ (trialSuccess_measurable hb p hp s v i) hf

theorem useful_of_row_failure (hb : TrialBorelStatementV2)
    (p : SlabParams) (hp : standing p) (s : SlabSample p) (v : Cell p)
    (i : Row p) (hi : i ∈ sourceRows p s v)
    (hf : (∑ w ∈ targets p v, ∫⁻ u in targetBoxV2 p v w,
      (trialLawV2 p s v i u) {ω | ¬ trialSuccess p s v i ω} ∂euclideanLebesgue) ≤
        ENNReal.ofReal (1/1000 : ℝ)) : usefulV2 p s v i := by
  refine ⟨(Finset.mem_filter.mp hi).2, ?_⟩
  intro w hw
  apply good_target_of_small_failure hb p hp s v i w
  exact (Finset.single_le_sum (fun _ _ => bot_le) hw).trans hf

theorem useful_fraction (hb : TrialBorelStatementV2)
    (p : SlabParams) (hp : standing p) (s : SlabSample p) (v : Cell p)
    (hf : failureSumV2 p s v (fun i ω => trialSuccess p s v i ω) ≤
      ENNReal.ofReal ((1/10000 : ℝ) * (sourceRows p s v).card)) :
    (0.9 : ℝ) * (sourceRows p s v).card ≤ (usefulRowsV2 p s v).card := by
  let bad := (sourceRows p s v).filter (fun i => ¬ usefulV2 p s v i)
  let score := fun i => ∑ w ∈ targets p v, ∫⁻ u in targetBoxV2 p v w,
    (trialLawV2 p s v i u) {ω | ¬ trialSuccess p s v i ω} ∂euclideanLebesgue
  have hbad (i : Row p) (hi : i ∈ bad) : ENNReal.ofReal (1/1000 : ℝ) ≤ score i := by
    obtain ⟨hi, hnu⟩ := Finset.mem_filter.mp hi
    exact le_of_lt (lt_of_not_ge (fun h => hnu (useful_of_row_failure hb p hp s v i hi h)))
  have hlower : (bad.card : ℝ≥0∞) * ENNReal.ofReal (1/1000 : ℝ) ≤
      failureSumV2 p s v (fun i ω => trialSuccess p s v i ω) := by
    calc
      _ = ∑ _i ∈ bad, ENNReal.ofReal (1/1000 : ℝ) := by simp
      _ ≤ ∑ i ∈ bad, score i := Finset.sum_le_sum hbad
      _ ≤ ∑ i ∈ sourceRows p s v, score i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => bot_le)
      _ = _ := rfl
  have hbound : ENNReal.ofReal ((bad.card : ℝ) * (1/1000 : ℝ)) ≤
      ENNReal.ofReal ((1/10000 : ℝ) * (sourceRows p s v).card) := by
    simpa only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ bad.card),
      ENNReal.ofReal_natCast] using hlower.trans hf
  have hbound' := (ENNReal.ofReal_le_ofReal_iff
    (by positivity : (0 : ℝ) ≤ (1/10000 : ℝ) * (sourceRows p s v).card)).mp hbound
  have hgood : (sourceRows p s v).filter (usefulV2 p s v) = usefulRowsV2 p s v := by
    ext i
    simp only [sourceRows, usefulRowsV2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_iff_right_of_imp (fun h => h.1)
  have hpart := Finset.card_filter_add_card_filter_not
    (s := sourceRows p s v) (usefulV2 p s v)
  rw [hgood] at hpart
  have hpart' : ((usefulRowsV2 p s v).card : ℝ) + (bad.card : ℝ) =
      (sourceRows p s v).card := by exact_mod_cast hpart
  linarith

theorem occupancy_bound (p : SlabParams) (hp : standing p) (s : SlabSample p)
    (v : Cell p) (H : ℝ) (hc : certificate p H v s) :
    (occupancy p (initial p s) v : ℝ) ≤ H * D p := by
  have hsub : Finset.univ.filter (fun i => inCell p v (initial p s i)) ⊆ visitors p s v := by
    intro i hi
    have hi' := (inCell_iff_local_cell_v2 p hp v (initial p s i)).mp
      (Finset.mem_filter.mp hi).2
    have hd := OAI.HardSphere.Groups.centeredCell_distance hi'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, zeroTime, ?_⟩
    exact hd.trans (by norm_num)
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hc.2.2.2.1

theorem UsefulMarkovStatementV2_holds : SFLean.Full.Fix2.LTOR.UsefulMarkovStatementV2 := by
  intro hcount hhalf hb p hp H hH hf s hs v hc
  exact ⟨(hcount hhalf p hp H hH s hs v hc).1,
    useful_fraction hb p hp s v (hf s hs v hc), occupancy_bound p hp s v H hc⟩

end SFLean.Full.W.F2LTO013
