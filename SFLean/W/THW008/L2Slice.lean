module

public import SFLean.W.THW008.Coordinates
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW008

theorem measurable_of_dist_measurable {A E : Type*} [MeasurableSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (f : A → E) (hf : ∀ z, Measurable (fun x => dist (f x) z)) : Measurable f := by
  apply measurable_of_isOpen
  intro s hs
  choose ε hε hsub using fun x : s => (Metric.isOpen_iff.mp hs x x.property)
  obtain ⟨T, hT, hcover⟩ := isOpen_iUnion_countable
    (fun x : s => Metric.ball x.val (ε x)) (fun _ => Metric.isOpen_ball)
  have heq : s = ⋃ x : s, Metric.ball x.val (ε x) := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hε _)⟩
    · intro hz
      obtain ⟨x, hx⟩ := mem_iUnion.mp hz
      exact hsub x hx
  rw [heq, ← hcover, preimage_iUnion₂]
  exact MeasurableSet.biUnion hT fun x _ => measurableSet_lt (hf x.val) measurable_const

section Product
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SigmaFinite μ] [SigmaFinite ν]

def sliceL2 (f : A × B → ℂ) (y : B) : Lp ℂ 2 μ :=
  if h : MemLp (fun x => f (x,y)) 2 μ then h.toLp (fun x => f (x,y)) else 0

theorem sliceL2_coe {f : A × B → ℂ} {y : B}
    (h : MemLp (fun x => f (x,y)) 2 μ) :
    (sliceL2 μ f y : A → ℂ) =ᵐ[μ] (fun x => f (x,y)) := by
  simpa only [sliceL2, dif_pos h] using h.coeFn_toLp

theorem measurable_slice_eLpNorm {f : A × B → ℂ} (hf : StronglyMeasurable f) :
    Measurable (fun y => eLpNorm (fun x => f (x,y)) 2 μ) := by
  have heq : (fun y => eLpNorm (fun x => f (x,y)) 2 μ) =
      (fun y => (∫⁻ x, ‖f (x,y)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1/2 : ℝ)) := by
    funext y
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)
      (show AEStronglyMeasurable (fun x => f (x,y)) μ from
        (hf.comp_measurable measurable_prodMk_right).aestronglyMeasurable)]
    norm_num
  rw [heq]
  exact (hf.measurable.enorm.pow_const (2 : ℝ)).lintegral_prod_left'.pow_const _

theorem sliceL2_stronglyMeasurable [MeasureTheory.IsSeparable μ]
    {f : A × B → ℂ} (hf : StronglyMeasurable f) : StronglyMeasurable (sliceL2 μ f) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  borelize ↥(Lp ℂ 2 μ)
  apply Measurable.stronglyMeasurable
  apply measurable_of_dist_measurable
  intro z
  have hgood : MeasurableSet {y | MemLp (fun x => f (x,y)) 2 μ} := by
    have heq : {y | MemLp (fun x => f (x,y)) 2 μ} =
        {y | eLpNorm (fun x => f (x,y)) 2 μ < ⊤} := by
      rfl
    rw [heq]
    exact measurableSet_lt (measurable_slice_eLpNorm μ hf) measurable_const
  have hm := (measurable_slice_eLpNorm μ
    (hf.sub ((Lp.stronglyMeasurable z).comp_measurable measurable_fst))).ennreal_toReal
  have heq : (fun y => dist (sliceL2 μ f y) z) =
      (fun y => if MemLp (fun x => f (x,y)) 2 μ then
        (eLpNorm (fun x => f (x,y) - z x) 2 μ).toReal else dist 0 z) := by
    funext y
    by_cases h : MemLp (fun x => f (x,y)) 2 μ
    · simp only [if_pos h, sliceL2, dif_pos h, Lp.dist_def]
      congr 1
      exact eLpNorm_congr_ae (h.coeFn_toLp.sub ae_eq_rfl)
    · simp [sliceL2, h]
  rw [heq]
  exact hm.ite hgood measurable_const

theorem sliceL2_memLp_ae {f : A × B → ℂ} (hf : StronglyMeasurable f)
    (hLp : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x => f (x,y)) 2 μ := by
  have hint := hLp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  filter_upwards [hint.prod_left_ae] with y hy
  exact (memLp_two_iff_integrable_sq_norm
    (hf.comp_measurable measurable_prodMk_right).aestronglyMeasurable).mpr hy

theorem sliceL2_norm_sq {f : A × B → ℂ} {y : B}
    (h : MemLp (fun x => f (x,y)) 2 μ) :
    ‖sliceL2 μ f y‖^2 = ∫ x, ‖f (x,y)‖^2 ∂μ := by
  rw [OAI.IndicatorStrong.norm_sq_integral]
  exact integral_congr_ae ((sliceL2_coe μ h).fun_comp (fun z => ‖z‖^2))

theorem sliceL2_integrable_norm_sq {f : A × B → ℂ} (hf : StronglyMeasurable f)
    (hLp : MemLp f 2 (μ.prod ν)) : Integrable (fun y => ‖sliceL2 μ f y‖^2) ν := by
  have hint := hLp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  refine hint.integral_prod_right.congr ?_
  filter_upwards [sliceL2_memLp_ae μ ν hf hLp] with y hy
  exact (sliceL2_norm_sq μ hy).symm

theorem sliceL2_integral_norm_sq {f : A × B → ℂ} (hf : StronglyMeasurable f)
    (hLp : MemLp f 2 (μ.prod ν)) :
    (∫ y, ‖sliceL2 μ f y‖^2 ∂ν) = ∫ z, ‖f z‖^2 ∂μ.prod ν := by
  have hint := hLp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  rw [integral_prod_symm _ hint]
  apply integral_congr_ae
  filter_upwards [sliceL2_memLp_ae μ ν hf hLp] with y hy
  exact sliceL2_norm_sq μ hy

theorem sliceL2_sub_ae {f h : A × B → ℂ}
    (hf : StronglyMeasurable f) (hh : StronglyMeasurable h)
    (hLf : MemLp f 2 (μ.prod ν)) (hLh : MemLp h 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, sliceL2 μ (f-h) y = sliceL2 μ f y - sliceL2 μ h y := by
  filter_upwards [sliceL2_memLp_ae μ ν hf hLf, sliceL2_memLp_ae μ ν hh hLh] with y hy hz
  apply Lp.ext
  exact (sliceL2_coe μ (f := f-h) (y := y) (hy.sub hz)).trans
    (((sliceL2_coe μ hy).sub (sliceL2_coe μ hz)).symm.trans
      (Lp.coeFn_sub _ _).symm)

end Product
end SFLean.Full.W.THW008
