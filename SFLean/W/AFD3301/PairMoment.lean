module

public import SFLean.W.AFD3301.Regroup
public import SFLean.W.AFD3301.ZeroSectors
public import SFLean.W.THW072.SectorWeights

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD3301
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open Contrib.AFD33 Contrib.AFD3301

theorem ColorPositiveInsidePositionLawStatement_holds : ColorPositiveInsidePositionLawStatement := by
  intro p _hp J O m σ l hm hσ _hk hl hloc j hj f C _hC hf hfb
  have := THX002.configLaw_sigmaFinite p.geometry j.val
  have := THX002.configLaw_sigmaFinite p.geometry (J-j.val)
  have hsp := THW072.stateValid_spectral hσ
  have hρ := (hloc.2.2 j hj).1
  have hρsp := THW072.stateValid_spectral hρ
  have hc : 0 ≤ (J.choose j.val : ℝ) := Nat.cast_nonneg _
  have hb : Measurable (fun X : Config J => sectorFactor m j.val X) :=
    (THW072.sectorFactor_continuous hm j.val).measurable
  have hb₁ : ∀ X : Config J, sectorFactor m j.val X ^ 2 ≤ 1 :=
    THW072.sectorFactor_sq_le_one hm j.val
  let ψ := regroupField (Nat.le_of_lt_succ j.isLt)
    (stateField σ (J.choose j.val : ℝ) (fun X => sectorFactor m j.val X))
  let φ := stateField (l.inside j) (l.weight j) (fun _ => 1)
  have hψ := regroupField_measurable (Nat.le_of_lt_succ j.isLt)
    (stateField_measurable σ (J.choose j.val : ℝ) hb)
  have hψ₂ := regroupField_memLp (Nat.le_of_lt_succ j.isLt)
    (stateField_memLp hsp hc hb hb₁)
  have hφ := stateField_measurable (l.inside j) (l.weight j) (measurable_const (a := (1 : ℝ)))
  have hφ₂ := stateField_memLp hρsp hj.le (measurable_const (a := (1 : ℝ)))
    (fun _ => by norm_num : ∀ _ : Config j.val, (1 : ℝ) ^ 2 ≤ 1)
  have hKψ := regroupStateField_kernel (Nat.le_of_lt_succ j.isLt) hsp hc hb hb₁
  have hKφ := stateField_kernel hρsp hj.le (measurable_const (a := (1 : ℝ)))
    (fun _ => by norm_num : ∀ _ : Config j.val, (1 : ℝ) ^ 2 ≤ 1)
  have he : fieldKernel (ν := Measure.count.prod (configLaw p.geometry (J-j.val))) ψ
      =ᵐ[(configLaw p.geometry j.val).prod (configLaw p.geometry j.val)]
        fieldKernel (ν := Measure.count) φ := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (fieldKernel_measurable hψ) (fieldKernel_measurable hφ))).mpr
    filter_upwards [hKψ, hKφ, (hl.2 j hj).1] with X hXψ hXφ hXl
    filter_upwards [hXψ, hXφ, hXl] with Y hYψ hYφ hYl
    change fieldKernel (ν := Measure.count.prod (configLaw p.geometry (J-j.val))) ψ (X,Y) =
      fieldKernel (ν := Measure.count) φ (X,Y)
    rw [hYψ, hYφ]
    simp only [Complex.ofReal_one, mul_one]
    have hn : (l.weight j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    have hrel := (eq_div_iff hn).mp hYl.2
    change (∫ Z, sectorKernel σ m j.val
      (joinConfig (Nat.le_of_lt_succ j.isLt) X Z)
      (joinConfig (Nat.le_of_lt_succ j.isLt) Y Z) ∂configLaw p.geometry (J-j.val)) = _
    rw [← hrel, mul_comm]
  have heTest := field_weighted_integral_eq hψ hφ hψ₂ hφ₂ he hf hfb
  have heψ := regroupStateField_test_integral hσ j hc hb hb₁ hf hfb
  have heφ := stateField_test_integral hρ hj.le (measurable_const (a := (1 : ℝ)))
    (fun _ => by norm_num : ∀ _ : Config j.val, (1 : ℝ) ^ 2 ≤ 1) hf hfb
  change (∫ z, f z.1 * ‖ψ z‖ ^ 2
      ∂(configLaw p.geometry j.val).prod (Measure.count.prod (configLaw p.geometry (J-j.val)))) =
    ∫ z, f z.1 * ‖φ z‖ ^ 2 ∂(configLaw p.geometry j.val).prod Measure.count at heTest
  rw [heψ, heφ] at heTest
  simpa only [one_pow, one_mul] using heTest.symm

theorem ColorInsidePositionLawStatement_holds : ColorInsidePositionLawStatement :=
  ColorInsidePositionLawStatement_of_positive ColorPositiveInsidePositionLawStatement_holds

theorem ColorOrderedPairMomentStatement_holds :
    SFLean.Full.Contrib.AFD33.ColorOrderedPairMomentStatement :=
  ColorOrderedPairMomentStatement_of_insideLaw ColorInsidePositionLawStatement_holds

end SFLean.Full.W.AFD3301
