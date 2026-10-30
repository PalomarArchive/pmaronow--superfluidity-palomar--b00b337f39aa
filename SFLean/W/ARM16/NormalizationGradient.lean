module

public import SFLean.W.ARM16.Projection
public import SFLean.Full.Contrib.ARM16.RawGradient

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM16

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

theorem NormalizationGradientStatement_of_rawGradient
    (h : SFLean.Full.Contrib.ARM16.RawGradientEstimateStatement) :
    SFLean.Full.Contrib.ARM.NormalizationGradientStatement := by
  obtain ⟨A, hA, hraw⟩ := h
  intro C0 _hC0 hmass
  let C := max C0 (2*A)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro L hL r w hr hw j k hsmall
  filter_upwards [hraw L hL r w hr hw j k,
    normalized_ae_differentiable L hr w hw, normalized_derivatives_integrable L hr w hw,
    normalization_contraction L hr w hw] with X hrawX hd hi hcontract
  intro hX
  have hk : 0 ≤ k := (Nat.cast_nonneg _).trans hX
  have hsmall0 : C0*w.bound*k*r^3 ≤ 1/4 := by
    apply le_trans _ hsmall
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left C0 (2*A)) hw.2.2.2.2.1) hk) (pow_nonneg hr.le 3)
  have hm := (hmass L hL r w hr hw j k hsmall0 X hX).2
  obtain ⟨hrint, hrcost⟩ := hrawX hX
  refine ⟨normalizedOrbital_sq_integrable _ _ _ hw X,
    normalizedOrbital_sq_integral_eq_one _ _ _ X hm, hd, hi, ?_⟩
  have he := hcontract hm hrint
  have hcost : 0 ≤ w.cost :=
    (integral_nonneg (fun x => Finset.sum_nonneg (fun c _ => sq_nonneg _))).trans
      hw.2.2.2.2.2.2.2
  have hb : 0 ≤ w.cost+w.bound*k*r :=
    add_nonneg hcost (mul_nonneg (mul_nonneg hw.2.2.2.2.1 hk) hr.le)
  calc
    _ ≤ (4/3)*∑ p : Direction (j+1), ∫ y,
        realDirection (rawFunction L r w) p (Fin.cons y X)^2 ∂pointLaw (.torus L) := he
    _ ≤ (4/3)*(A*(w.cost+w.bound*k*r)) :=
      mul_le_mul_of_nonneg_left hrcost (by norm_num)
    _ ≤ C*(w.cost+w.bound*k*r) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hb
      have hC := le_max_right C0 (2*A)
      change 2*A ≤ C at hC
      linarith

end SFLean.Full.W.ARM16
