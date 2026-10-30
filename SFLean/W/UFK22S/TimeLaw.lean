module

public import SFLean.W.HFKA.Weights
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK22S

theorem timeLaw_ae_interior :
    ∀ᵐ s : Defs.Paths.Time ∂Fix2.OP.timeLaw, 0 < s.val ∧ s.val < 1 := by
  let : NullSingletonClass Operators.realLebesgue := by
    unfold Operators.realLebesgue
    infer_instance
  have hc : Measurable Fix2.OP.clampTime := by
    apply Continuous.measurable
    unfold Fix2.OP.clampTime
    fun_prop
  have hpred : MeasurableSet {s : Defs.Paths.Time | 0 < s.val ∧ s.val < 1} :=
    (isOpen_Ioo.preimage continuous_subtype_val).measurableSet
  rw [Fix2.OP.timeLaw]
  apply (ae_map_iff hc.aemeasurable hpred).2
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Operators.realLebesgue.ae_ne (0 : ℝ)),
    ae_restrict_of_ae (Operators.realLebesgue.ae_ne (1 : ℝ))] with s hs hzero hone
  change 0 < max 0 (min 1 s) ∧ max 0 (min 1 s) < 1
  rw [min_eq_right hs.2, max_eq_right hs.1]
  exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hzero), lt_of_le_of_ne hs.2 hone⟩

end SFLean.Full.W.UFK22S
