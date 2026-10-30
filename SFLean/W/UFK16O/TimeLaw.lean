module

public import SFLean.W.UFK16S.Evolution

@[expose] public section

/-! Two facts about the normalized time law: interior times have full measure, and
continuous integrands may be reflected. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.UFK16O

theorem timeLaw_interior :
    ∀ᵐ s ∂Fix2.OP.timeLaw, 0 < (s : Defs.Paths.Time).val ∧ (s : Defs.Paths.Time).val < 1 := by
  have hc : Continuous Fix2.OP.clampTime := by
    apply Continuous.subtype_mk
    fun_prop
  have hS : MeasurableSet {s : Defs.Paths.Time | 0 < s.val ∧ s.val < 1} :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  rw [Fix2.OP.timeLaw, ae_map_iff hc.measurable.aemeasurable hS, OPW001.realLebesgue_eq,
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  apply Eventually.of_forall
  intro x hx
  have hv : (Fix2.OP.clampTime x).val = x := by
    simp only [Fix2.OP.clampTime, min_eq_right hx.2.le, max_eq_right hx.1.le]
  simp only [mem_setOf_eq, hv]
  exact hx

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem timeLaw_reflect (F : Defs.Paths.Time → H) (hF : Continuous F) :
    (∫ s, F (unitInterval.symm s) ∂Fix2.OP.timeLaw) = ∫ s, F s ∂Fix2.OP.timeLaw := by
  rw [UFK16S.timeLaw_integral (fun s => F (unitInterval.symm s)) (hF.comp unitInterval.continuous_symm),
    UFK16S.timeLaw_integral _ hF, OPW001.realLebesgue_eq]
  have he : (∫ s in (0 : ℝ)..1, F (unitInterval.symm (Fix2.OP.clampTime s))) =
      ∫ s in (0 : ℝ)..1, F (Fix2.OP.clampTime (1 - s)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    dsimp only
    congr 1
    apply Subtype.ext
    simp only [Fix2.OP.clampTime, unitInterval.coe_symm_eq, min_eq_right hs.2,
      max_eq_right hs.1]
    rw [min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.2])]
  rw [he, intervalIntegral.integral_comp_sub_left (fun s => F (Fix2.OP.clampTime s)) 1]
  norm_num

end SFLean.Full.W.UFK16O
