module

public import SFLean.W.HFKA06.KernelBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA06

open Operators Contrib.BHYP

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

omit [DecidableEq ι] in
theorem periodicLaw_finite : IsFiniteMeasure (periodicLaw ι L) := by
  let : IsLocallyFiniteMeasure Operators.realLebesgue := by
    unfold Operators.realLebesgue
    infer_instance
  let : IsFiniteMeasure (Operators.realLebesgue.restrict (Ico 0 L.val)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  let : IsFiniteMeasure (Operators.circleLaw L) := by
    unfold Operators.circleLaw
    infer_instance
  unfold periodicLaw
  infer_instance

theorem kernelPair_zero_integrable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Defs.Paths.Duration)
    (f g : PeriodicL2 ι L) :
    Integrable (kernelPair (periodicLaw ι L)
      (periodicKernel ι L κ G (fun _ => 0) t) f g)
        ((periodicLaw ι L).prod (periodicLaw ι L)) := by
  let := periodicLaw_finite ι L
  obtain ⟨C, _, hb⟩ := periodicKernel_zero_uniform_bound ι L κ hκ t
  have hi : Integrable (fun z : Periodic ι L × Periodic ι L =>
      C * (‖g z.1‖ * ‖f z.2‖)) ((periodicLaw ι L).prod (periodicLaw ι L)) :=
    (((Lp.memLp g).integrable (by norm_num)).norm.mul_prod
      ((Lp.memLp f).integrable (by norm_num)).norm).const_mul C
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact ((Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul
      (measurable_periodicKernel_zero ι L κ hκ G hG t)).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd) |>.aestronglyMeasurable
  · rw [kernelPair, norm_mul, norm_mul, norm_star]
    calc
      _ ≤ ‖g z.1‖ * C * ‖f z.2‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb G hG z.1 z.2)
          (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

end SFLean.Full.W.HFKA06
