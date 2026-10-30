module

public import SFLean.W.RESID314.Cyclic

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID314
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

theorem weighted_loop_cut (q : Parameters) (J : ℕ)
    (hg : IsOpen (physicalRegion q.geometry)) {V : R3 → ℝ}
    (hV : boundedField q.geometry V) (s t : Duration) (hst : s.val+t.val = beta q) :
    (AMM25.weightedLoopMeasure q J V).map
      (fun x => configurationAt q.geometry x (prefixTime s t oneTime)) =
    (AMM25.weightedLoopMeasure q J V).map
      (fun x => configurationAt q.geometry x zeroTime) := by
  have hw : Measurable (fun x : Path J =>
      ENNReal.ofReal (Real.exp (beta q * timePotential V x))) :=
    ((AMM25.measurable_timePotential hV).const_mul (beta q)).exp.ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro F hF
  have hFc : Measurable (fun Y : Start J => F (fun i => canonical q.geometry (Y i))) :=
    hF.comp (CMM25.measurable_configuration_canonical q.geometry J)
  have hc : Measurable (fun x : Path J =>
      F (configurationAt q.geometry x (prefixTime s t oneTime))) :=
    hF.comp (CMM25.measurable_configurationAt q.geometry J _)
  have hz : Measurable (fun x : Path J => F (configurationAt q.geometry x zeroTime)) :=
    hF.comp (CMM25.measurable_configurationAt q.geometry J _)
  rw [lintegral_map hF (CMM25.measurable_configurationAt q.geometry J _),
    lintegral_map hF (CMM25.measurable_configurationAt q.geometry J _),
    AMM25.weightedLoopMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hw hc,
    lintegral_withDensity_eq_lintegral_mul _ hw hz]
  simp only [Pi.mul_apply]
  simp_rw [mul_comm (ENNReal.ofReal (Real.exp (_ * _))) (F _)]
  exact (loop_cut_weighted q J hg hV s t hst F hF).trans
    (AMM25.loop_initial_weighted q J hg hV _ hFc).symm

theorem normalized_loop_cut (q : Parameters) (hq : basicRanges q) (J : ℕ)
    {V : R3 → ℝ} (hV : boundedField q.geometry V) (s t : Duration)
    (hst : s.val+t.val = beta q) :
    (AMM25.normalizedLoopMeasure q J V).map
      (fun x => configurationAt q.geometry x (prefixTime s t oneTime)) =
      fieldEquilibrium q J V := by
  calc
    _ = (AMM25.normalizedLoopMeasure q J V).map
        (fun x => configurationAt q.geometry x zeroTime) := by
      rw [AMM25.normalizedLoopMeasure,
        Measure.map_smul _ (CMM25.measurable_configurationAt q.geometry J _).aemeasurable,
        Measure.map_smul _ (CMM25.measurable_configurationAt q.geometry J _).aemeasurable,
        weighted_loop_cut q J (CMM25.physicalRegion_isOpen q hq) hV s t hst]
    _ = _ := CMM25.normalized_loop_initial_canonical q hq J hV

theorem normalized_loop_cut_interior (q : Parameters) (hq : basicRanges q) (J : ℕ)
    {V : R3 → ℝ} (hV : boundedField q.geometry V) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (AMM25.normalizedLoopMeasure q J V).map
      (fun x => configurationAt q.geometry x (clampTime u)) = fieldEquilibrium q J V := by
  have hβ : 0 < beta q := inv_pos.mpr hq.2.2.2.2.2.1
  let s : Duration := ⟨beta q * u, mul_pos hβ hu.1⟩
  let t : Duration := ⟨beta q * (1-u), mul_pos hβ (sub_pos.mpr hu.2)⟩
  have hst : s.val+t.val = beta q := by dsimp [s, t]; ring
  have htime : prefixTime s t oneTime = clampTime u := by
    apply Subtype.ext
    change s.val / (s.val+t.val) * 1 = min 1 (max 0 u)
    rw [hst, mul_one, max_eq_right hu.1.le, min_eq_right hu.2.le]
    dsimp [s]
    field_simp
  rw [← htime]
  exact normalized_loop_cut q hq J hV s t hst

theorem timeLaw_interior : ∀ᵐ u ∂timeLaw, u ∈ Ioo (0 : ℝ) 1 := by
  rw [AFD09.timeLaw_eq_real, OPW001.realLebesgue_eq,
    ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(MeasureSpace.volume : Measure ℝ).ae_ne 0,
    (MeasureSpace.volume : Measure ℝ).ae_ne 1] with u h0 h1 hu
  exact ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 h1⟩

theorem LoopCutMarginalStatement_holds :
    SFLean.Full.Contrib.CMM25.LoopCutMarginalStatement := by
  intro q hq _hZ J _hJ _hJN V hV
  filter_upwards [timeLaw_interior] with u hu
  exact normalized_loop_cut_interior q hq J hV hu

end SFLean.Full.W.RESID314
