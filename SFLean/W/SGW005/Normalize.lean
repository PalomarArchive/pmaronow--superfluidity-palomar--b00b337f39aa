module

public import SFLean.Full.Surgery.FoundationNodes
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Full.W.SGW005

variable {E P : Type} [MeasurableSpace E] [MeasurableSpace P]

def boundedKernel (K : Kernel E P) : Kernel E P where
  toFun e := (max 1 (K e Set.univ))⁻¹ • K e
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (measurable_const.max (K.measurable_coe MeasurableSet.univ)).inv.mul
      (K.measurable_coe hs)

theorem boundedKernel_finite (K : Kernel E P) : IsFiniteKernel (boundedKernel K) := by
  refine ⟨1, by simp, fun e => ?_⟩
  change ((max 1 (K e Set.univ))⁻¹ • K e) Set.univ ≤ 1
  simp only [Measure.smul_apply, smul_eq_mul]
  exact (mul_le_mul_right (le_max_right 1 (K e Set.univ)) _).trans
    (ENNReal.inv_mul_le_one _)

theorem BoundedNormalizeStatement_holds :
    SFLean.Full.Surgery.BoundedNormalizeStatement := by
  intro E P _ _ K hK
  refine ⟨boundedKernel K, boundedKernel_finite K, fun e => ⟨rfl, ?_⟩⟩
  change K e = max 1 (K e Set.univ) • ((max 1 (K e Set.univ))⁻¹ • K e)
  rw [smul_smul, ENNReal.mul_inv_cancel, one_smul]
  · exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  · exact max_ne_top (by simp) (hK e)

theorem CheckedKernelStatement_holds :
    SFLean.Full.Surgery.CheckedKernelStatement := by
  intro E P _ _ K hK w hw hw1
  obtain ⟨N, hN, hrecover⟩ := BoundedNormalizeStatement_holds K hK
  let : IsFiniteKernel N := hN
  let Q := N.withDensity (fun e x => w (e, x))
  let H : Kernel E P :=
    { toFun := fun e => max 1 (K e Set.univ) • Q e
      measurable' := by
        apply Measure.measurable_of_measurable_coe
        intro s hs
        simp only [Measure.smul_apply, smul_eq_mul]
        exact (measurable_const.max (K.measurable_coe MeasurableSet.univ)).mul
          (Q.measurable_coe hs) }
  have hH (e : E) : H e = (K e).withDensity (fun x => w (e, x)) := by
    change max 1 (K e Set.univ) • Q e = _
    rw [show Q e = (N e).withDensity (fun x => w (e, x)) from
      Kernel.withDensity_apply N (f := fun e x => w (e, x)) hw e]
    rw [← withDensity_smul_measure, ← (hrecover e).2]
  refine ⟨H, hH, fun e => ?_⟩
  rw [hH e, withDensity_apply _ MeasurableSet.univ]
  apply ne_top_of_le_ne_top (hK e)
  calc
    ∫⁻ x in Set.univ, w (e, x) ∂K e ≤ ∫⁻ _ in Set.univ, 1 ∂K e :=
      lintegral_mono fun x => hw1 (e, x)
    _ = K e Set.univ := by simp

end SFLean.Full.W.SGW005
