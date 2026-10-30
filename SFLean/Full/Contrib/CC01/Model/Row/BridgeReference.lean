module

public import SFLean.Full.Contrib.CC01.Model.Row.Bounds
public import SFLean.Full.Contrib.CC01.Model.Row.KernelOrder
public import SFLean.W.LNX046.MassUpper

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI

def freeRowKernel (δ : Duration) : Kernel (R3 × R3) Path where
  toFun z := bridgeMeasure δ z.1 z.2
  measurable' := by
    unfold bridgeMeasure
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.smul_apply, smul_eq_mul]
    apply Measurable.mul
    · have hh : Continuous (fun z : R3 × R3 =>
          SFLean.Full.Defs.Paths.heatDensity δ (z.2-z.1)) := by
        unfold SFLean.Full.Defs.Paths.heatDensity
        fun_prop
      exact hh.measurable.ennreal_ofReal
    · exact (Measure.measurable_coe hs).comp (SFLean.Full.W.LNX045.measurable_bridgeLaw δ)

theorem freeRowKernel_finite (δ : Duration) : IsFiniteKernel (freeRowKernel δ) := by
  refine ⟨⟨ENNReal.ofReal ((4*Real.pi*δ.val) ^ (-(3/2) : ℝ)), ENNReal.ofReal_lt_top, ?_⟩⟩
  intro z
  letI := SFLean.Full.W.LNX046.bridgeLaw_probability δ z.1 z.2
  change (bridgeMeasure δ z.1 z.2) univ ≤ _
  simp only [bridgeMeasure, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.ofReal_le_ofReal (SFLean.Full.W.LNX046.heatDensity_le_free δ (z.2-z.1))

/-- Restrict the endpoint parameter, without conditioning or normalizing the bridge. -/
def boundedRowKernel (δ : Duration) : Kernel (R3 × R3) Path :=
  Kernel.piecewise (s := {z : R3 × R3 | dist z.1 z.2 ≤ 40})
    (measurableSet_le (by fun_prop) measurable_const) (freeRowKernel δ) 0

theorem boundedRowKernel_finite (δ : Duration) : IsFiniteKernel (boundedRowKernel δ) := by
  letI := freeRowKernel_finite δ
  unfold boundedRowKernel
  infer_instance

theorem boundedRowKernel_of_near (δ : Duration) (z : R3 × R3) (hz : dist z.1 z.2 ≤ 40) :
    boundedRowKernel δ z = bridgeMeasure δ z.1 z.2 := by
  simp only [boundedRowKernel, Kernel.piecewise_apply, hz, mem_setOf_eq, if_true]
  rfl

theorem boundedRowKernel_of_far (δ : Duration) (z : R3 × R3) (hz : ¬dist z.1 z.2 ≤ 40) :
    boundedRowKernel δ z = 0 := by
  simp only [boundedRowKernel, Kernel.piecewise_apply, hz, mem_setOf_eq, if_false, Kernel.zero_apply]

theorem bounds_of_scaled_joint_le (δ : Duration) (c : ℝ≥0∞) (hc : 0 < c) (hct : c ≠ ⊤)
    (J : Measure ((R3 × R3) × Path)) [IsFiniteMeasure J]
    (h : c • J ≤ J.fst.compProd (boundedRowKernel δ)) :
    ∀ᵐ z ∂J.fst, dist z.1 z.2 ≤ 40 ∧ c • J.condKernel z ≤ bridgeMeasure δ z.1 z.2 := by
  letI := boundedRowKernel_finite δ
  letI := scaleKernel_finite J.condKernel c hct
  have hle : J.fst.compProd (Concrete.scaleKernel c J.condKernel) ≤ J.fst.compProd (boundedRowKernel δ) := by
    rw [compProd_smul_right _ _ c hct, J.disintegrate J.condKernel]
    exact h
  have hk := kernel_le_of_compProd_le J.fst (Concrete.scaleKernel c J.condKernel) (boundedRowKernel δ) hle
  filter_upwards [hk] with z hz
  have hnear : dist z.1 z.2 ≤ 40 := by
    by_contra hn
    have hh := hz univ
    rw [boundedRowKernel_of_far δ z hn] at hh
    change Concrete.scaleKernel c J.condKernel z univ ≤ 0 at hh
    have hm : Concrete.scaleKernel c J.condKernel z univ = c := by
      change (c • J.condKernel z) univ = c
      simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [hm] at hh
    exact (not_le.mpr hc) hh
  exact ⟨hnear, (boundedRowKernel_of_near δ z hnear) ▸ hz⟩

theorem scaled_joint_le_of_bounds (δ : Duration) (c : ℝ≥0∞) (hct : c ≠ ⊤)
    (J : Measure ((R3 × R3) × Path)) [IsFiniteMeasure J]
    (h : ∀ᵐ z ∂J.fst, dist z.1 z.2 ≤ 40 ∧
      c • J.condKernel z ≤ bridgeMeasure δ z.1 z.2) :
    c • J ≤ J.fst.compProd (boundedRowKernel δ) := by
  letI := boundedRowKernel_finite δ
  letI := scaleKernel_finite J.condKernel c hct
  have hk : ∀ᵐ z ∂J.fst, Concrete.scaleKernel c J.condKernel z ≤ boundedRowKernel δ z := by
    filter_upwards [h] with z hz
    rw [boundedRowKernel_of_near δ z hz.1]
    exact hz.2
  have hh := compProd_mono_of_ae_le J.fst (Concrete.scaleKernel c J.condKernel)
    (boundedRowKernel δ) hk
  rwa [compProd_smul_right _ _ c hct, J.disintegrate J.condKernel] at hh

end SFLean.Full.Contrib.CC01.Model.Row
