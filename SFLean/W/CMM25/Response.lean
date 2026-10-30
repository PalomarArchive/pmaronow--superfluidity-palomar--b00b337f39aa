module

public import SFLean.W.CMM25.Geometry

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM25
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.CMM25

theorem field_sum_integrable (q : Parameters) (hZ : CanonicalPositivityStatement q)
    (J : ℕ) (hJ : J ≤ q.N) {W V : R3 → ℝ}
    (hW : boundedField q.geometry W) (hV : boundedField q.geometry V) :
    Integrable (fun X : Start J => ∑ i : Fin J, W (X i)) (fieldEquilibrium q J V) := by
  let : IsProbabilityMeasure (fieldEquilibrium q J V) := by
    simpa only [one_mul] using
      AMM25.field_equilibrium_probability q J hJ hZ hV (u := 1) (by simp)
  apply Integrable.of_bound (AMM25.field_sum_measurable hW.1).aestronglyMeasurable J
  filter_upwards [] with X
  have hb := AMM25.field_sum_bounds hW X
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

theorem physical_log_derivative_time_average
    (q : Parameters) (hq : basicRanges q) (hZ : CanonicalPositivityStatement q)
    (J : ℕ) (hJ : J ≤ q.N) {W : R3 → ℝ} (hW : boundedField q.geometry W)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun v => Real.log (fieldPartition q J (fun y => v * W y)).toReal)
      (beta q * ∫ t : ℝ, (∫ x, ∑ i : Fin J, W (x (clampTime t) i)
        ∂AMM25.normalizedLoopMeasure q J (fun y => u * W y)) ∂timeLaw) u := by
  have hg := physicalRegion_isOpen q hq
  have hd := AMM25.physical_log_derivative_mean q J hJ hg hZ hW hu
  rwa [AMM25.normalized_loop_time_mean q J hJ hg hZ hW (AMM25.boundedField_smul hW hu)]
    at hd

theorem loop_time_mean_of_cutMarginal (hcut : LoopCutMarginalStatement)
    (q : Parameters) (hq : basicRanges q) (hZ : CanonicalPositivityStatement q)
    (J : ℕ) (hJpos : 0 < J) (hJ : J ≤ q.N) {W V : R3 → ℝ}
    (hW : boundedField q.geometry W) (hV : boundedField q.geometry V) :
    (∫ x, timePotential W x ∂AMM25.normalizedLoopMeasure q J V) =
      ∫ X, ∑ i : Fin J, W (X i) ∂fieldEquilibrium q J V := by
  let : IsProbabilityMeasure timeLaw := AMM.timeLaw_probability
  rw [AMM25.normalized_loop_time_mean q J hJ (physicalRegion_isOpen q hq) hZ hW hV]
  calc
    _ = ∫ _t : ℝ, (∫ X, ∑ i : Fin J, W (X i) ∂fieldEquilibrium q J V) ∂timeLaw := by
      apply integral_congr_ae
      filter_upwards [hcut q hq hZ J hJpos hJ V hV] with t ht
      rw [← ht, integral_map (measurable_configurationAt q.geometry J (clampTime t)).aemeasurable
        (AMM25.field_sum_measurable hW.1).aestronglyMeasurable]
      simp_rw [field_sum_configurationAt hW]
    _ = _ := by simp

theorem FieldDerivativeSupplyStatement_of_cutMarginal (hcut : LoopCutMarginalStatement) :
    SFLean.Full.Contrib.CMM.FieldDerivativeSupplyStatement := by
  intro q hq hZ J hJ W hW u hu
  by_cases hzero : J = 0
  · subst J
    exact AMM25.field_derivative_vacuum q hW hZ u
  refine ⟨field_sum_integrable q hZ J hJ hW (AMM25.boundedField_smul hW hu), ?_⟩
  have hd := AMM25.physical_log_derivative_mean q J hJ (physicalRegion_isOpen q hq) hZ hW hu
  rw [loop_time_mean_of_cutMarginal hcut q hq hZ J (Nat.pos_of_ne_zero hzero) hJ hW
    (AMM25.boundedField_smul hW hu)] at hd
  exact hd.hasDerivWithinAt

theorem field_derivative_vacuum (q : Parameters) {W : R3 → ℝ}
    (hW : boundedField q.geometry W) (hZ : CanonicalPositivityStatement q) (u : ℝ) :
    Integrable (fun X : Start 0 => ∑ i : Fin 0, W (X i))
      (fieldEquilibrium q 0 (fun y => u * W y)) ∧
    HasDerivWithinAt (fun v => Real.log (fieldPartition q 0 (fun y => v * W y)).toReal)
      (beta q * ∫ X, ∑ i : Fin 0, W (X i)
        ∂fieldEquilibrium q 0 (fun y => u * W y)) (Icc 0 1) u :=
  AMM25.field_derivative_vacuum q hW hZ u

theorem field_derivative_const (q : Parameters) (hq : basicRanges q)
    (hZ : CanonicalPositivityStatement q) (J : ℕ) (hJ : J ≤ q.N)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Integrable (fun _X : Start J => ∑ _i : Fin J, c)
      (fieldEquilibrium q J (fun _ => u * c)) ∧
    HasDerivWithinAt (fun v => Real.log (fieldPartition q J (fun _ => v * c)).toReal)
      (beta q * ∫ _X, ∑ _i : Fin J, c ∂fieldEquilibrium q J (fun _ => u * c))
      (Icc 0 1) u :=
  AMM25.field_derivative_const q J hJ (physicalRegion_isOpen q hq) hZ hc hu

theorem field_log_response_bounds
    (q : Parameters) (hq : basicRanges q) (hZ : CanonicalPositivityStatement q)
    (J : ℕ) (hJ : J ≤ q.N) {W : R3 → ℝ} (hW : boundedField q.geometry W)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ d : ℝ, HasDerivAt (fun v => Real.log (fieldPartition q J (fun y => v * W y)).toReal) d u ∧
      0 ≤ d ∧ d ≤ beta q * J := by
  have hg := physicalRegion_isOpen q hq
  have hV := AMM25.boundedField_smul hW hu
  let P := AMM25.normalizedLoopMeasure q J (fun y => u * W y)
  let : IsProbabilityMeasure P := AMM25.normalized_loop_probability q J hJ hg hZ hV
  have hi : Integrable (timePotential (N := J) W) P :=
    AMM25.normalized_loop_observable_integrable q J hJ hg hZ hW hV
  have hb (x : Path J) := AMM.TimePotentialBoundStatement_holds q.geometry W hW J x
  have hmean0 : 0 ≤ ∫ x, timePotential W x ∂P :=
    integral_nonneg fun x => (hb x).1
  have hmeanJ : (∫ x, timePotential W x ∂P) ≤ J := by
    calc
      _ ≤ ∫ _x, (J : ℝ) ∂P :=
        integral_mono_ae hi (integrable_const _) (Filter.Eventually.of_forall fun x => (hb x).2)
      _ = _ := by simp
  have hbeta : 0 ≤ beta q := (inv_pos.mpr hq.2.2.2.2.2.1).le
  exact ⟨_, AMM25.physical_log_derivative_mean q J hJ hg hZ hW hu,
    mul_nonneg hbeta hmean0, mul_le_mul_of_nonneg_left hmeanJ hbeta⟩

end SFLean.Full.W.CMM25
