module

public import SFLean.W.HFKA06.KernelIntegrability

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK10S

open Operators Contrib.BHYP Contrib.HFKA

def lineGaussian (a u : ℝ) : ℝ :=
  (4 * Real.pi * a) ^ (-1 / 2 : ℝ) * Real.exp (-u ^ 2 / (4 * a))

def circleRepresentative (L : Length) (x : AddCircle L.val) : ℝ :=
  (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 x).val

def circleGaussian (L : Length) (a : ℝ) (x y : AddCircle L.val) : ℝ≥0∞ :=
  ∑' k : ℤ, ENNReal.ofReal
    (lineGaussian a (circleRepresentative L y - circleRepresentative L x + L.val * (k : ℝ)))

theorem lineGaussian_nonneg (a u : ℝ) (ha : 0 ≤ a) : 0 ≤ lineGaussian a u := by
  unfold lineGaussian
  positivity

theorem lineGaussian_pdf (a u : ℝ) (ha : 0 < a) : lineGaussian a u =
    ProbabilityTheory.gaussianPDFReal 0 ⟨2*a, by positivity⟩ u := by
  unfold lineGaussian ProbabilityTheory.gaussianPDFReal
  simp only [sub_zero]
  have h : (4 * Real.pi * a) ^ (-1 / 2 : ℝ) =
      (Real.sqrt (2 * Real.pi * (2*a)))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    congr 1
    · ring
    · norm_num
  rw [h]
  congr 2
  change -u^2 / (4*a) = -u^2 / (2*(2*a))
  ring

theorem periodize_lintegral (L : Length) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u in Ico 0 L.val, ∑' k : ℤ, f (u + L.val * (k : ℝ)) ∂realLebesgue) =
      ∫⁻ u, f u ∂realLebesgue := by
  have hr : realLebesgue = (MeasureTheory.volume : Measure ℝ) := rfl
  rw [hr, restrict_Ico_eq_restrict_Ioc]
  rw [lintegral_tsum (fun (k : ℤ) =>
    (show Measurable (fun u : ℝ => f (u + L.val * (k : ℝ))) from by
      fun_prop).aemeasurable)]
  let e : ℤ ≃ AddSubgroup.zmultiples L.val :=
    Equiv.ofInjective (fun n : ℤ => n • L.val) (zsmul_left_strictMono L.property).injective
  have h := (isAddFundamentalDomain_Ioc L.property 0).lintegral_eq_tsum'' f
  simp only [zero_add] at h
  rw [h, ← e.tsum_eq]
  apply tsum_congr
  intro k
  apply lintegral_congr
  intro u
  congr 1
  rw [AddAction.addSubgroup_vadd_def]
  change u + L.val * (k : ℝ) = k • L.val + u
  rw [zsmul_eq_mul]
  ring

theorem measurable_circleRepresentative (L : Length) : Measurable (circleRepresentative L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco L.val 0).measurable

theorem measurable_circleGaussian (L : Length) (a : ℝ) :
    Measurable (fun z : AddCircle L.val × AddCircle L.val => circleGaussian L a z.1 z.2) := by
  unfold circleGaussian lineGaussian
  apply Measurable.tsum
  intro k
  have h := measurable_circleRepresentative L
  exact (measurable_const.mul (((h.comp measurable_snd).sub
    (h.comp measurable_fst)).add_const _ |>.pow_const 2 |>.neg |>.div_const _ |>.exp)).ennreal_ofReal

theorem circleGaussian_symm (L : Length) (a : ℝ) (x y : AddCircle L.val) :
    circleGaussian L a x y = circleGaussian L a y x := by
  unfold circleGaussian
  rw [← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro k
  simp only [Equiv.neg_apply, Int.cast_neg]
  congr 1
  unfold lineGaussian
  congr 3
  ring

theorem circleGaussian_lintegral (L : Length) (a : ℝ) (ha : 0 < a)
    (x : AddCircle L.val) : (∫⁻ y, circleGaussian L a x y ∂circleLaw L) = 1 := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hm : Measurable (circleGaussian L a x) := (measurable_circleGaussian L a).of_uncurry_left
  unfold circleLaw
  rw [lintegral_map hm AddCircle.measurable_mk']
  have he : (∫⁻ u in Ico 0 L.val, circleGaussian L a x (u : AddCircle L.val) ∂realLebesgue) =
      ∫⁻ u in Ico 0 L.val, ∑' k : ℤ,
        ENNReal.ofReal (lineGaussian a ((u + L.val*(k : ℝ)) - circleRepresentative L x))
          ∂realLebesgue := by
    apply setLIntegral_congr_fun measurableSet_Ico
    intro u hu
    have hu' : u ∈ Ico 0 (0 + L.val) := by simpa using hu
    simp only [circleGaussian, circleRepresentative, AddCircle.equivIco_coe_eq hu']
    apply tsum_congr
    intro k
    congr 2
    ring
  rw [he, periodize_lintegral L
    (fun u => ENNReal.ofReal (lineGaussian a (u - circleRepresentative L x)))
    (by unfold lineGaussian; fun_prop)]
  have hg (u : ℝ) : lineGaussian a (u - circleRepresentative L x) =
      ProbabilityTheory.gaussianPDFReal (circleRepresentative L x) ⟨2*a, by positivity⟩ u := by
    rw [lineGaussian_pdf a _ ha, ProbabilityTheory.gaussianPDFReal_sub, zero_add]
  simp_rw [hg]
  apply ProbabilityTheory.lintegral_gaussianPDFReal_eq_one
  apply ne_of_gt
  change 0 < 2*a
  positivity

theorem circleGaussian_ne_top (L : Length) (a : ℝ) (ha : 0 < a)
    (x y : AddCircle L.val) : circleGaussian L a x y ≠ ⊤ := by
  have hs : Summable (fun k : ℤ =>
      lineGaussian a (circleRepresentative L y - circleRepresentative L x + L.val*(k : ℝ))) :=
    (HFKA.shiftedGaussian_summable (4*a) L.val
      (circleRepresentative L y - circleRepresentative L x) (by positivity) L.property).mul_left _
  unfold circleGaussian
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => lineGaussian_nonneg a _ ha.le) hs]
  exact ENNReal.ofReal_ne_top

theorem circleGaussian_integrable (L : Length) (a : ℝ) (ha : 0 < a)
    (x : AddCircle L.val) :
    Integrable (fun y => (circleGaussian L a x y).toReal) (circleLaw L) := by
  exact integrable_toReal_of_lintegral_ne_top
    (measurable_circleGaussian L a).of_uncurry_left.aemeasurable
    (by rw [circleGaussian_lintegral L a ha x]; exact ENNReal.one_ne_top)

theorem circleGaussian_integral (L : Length) (a : ℝ) (ha : 0 < a)
    (x : AddCircle L.val) :
    (∫ y, (circleGaussian L a x y).toReal ∂circleLaw L) = 1 := by
  rw [integral_toReal (measurable_circleGaussian L a).of_uncurry_left.aemeasurable
    (Filter.Eventually.of_forall fun y => (circleGaussian_ne_top L a ha x y).lt_top),
    circleGaussian_lintegral L a ha x, ENNReal.toReal_one]

end SFLean.Full.W.UFK10S
