module

public import SFLean.W.THW008.L2Slice
public import SFLean.W.THX006.Covariance

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID14

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] in
theorem tensor_memLp (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    MemLp (fun z : X × Y => u z.1 * v z.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
  have hu := (Lp.memLp u).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hv := (Lp.memLp v).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  simpa only [norm_mul, mul_pow] using hu.mul_prod hv

def tensorVector (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (tensor_memLp u v).toLp (fun z : X × Y => u z.1 * v z.2)

omit [SigmaFinite μ] in
theorem tensorVector_coe (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    tensorVector u v =ᵐ[μ.prod ν] (fun z : X × Y => u z.1 * v z.2) :=
  (tensor_memLp u v).coeFn_toLp

theorem tensorVector_inner (u w : Lp ℂ 2 μ) (v z : Lp ℂ 2 ν) :
    inner ℂ (tensorVector u v) (tensorVector w z) = inner ℂ u w * inner ℂ v z := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [tensorVector_coe u v, tensorVector_coe w z] with q hq hq'
  rw [hq, hq']
  simp only [RCLike.inner_apply, map_mul]
  ring

theorem tensorVector_orthonormal {I J : Type*} (a : HilbertBasis I ℂ (Lp ℂ 2 μ))
    (b : HilbertBasis J ℂ (Lp ℂ 2 ν)) :
    Orthonormal ℂ (fun q : I × J => tensorVector (a q.1) (b q.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, j⟩ ⟨k, l⟩
  rw [tensorVector_inner, orthonormal_iff_ite.mp a.orthonormal,
    orthonormal_iff_ite.mp b.orthonormal]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

variable [MeasureTheory.IsSeparable μ]

def sliceCoefficient (u : Lp ℂ 2 μ) (f : Lp ℂ 2 (μ.prod ν)) (y : Y) : ℂ :=
  inner ℂ u (THW008.sliceL2 μ f y)

theorem sliceCoefficient_memLp (u : Lp ℂ 2 μ) (f : Lp ℂ 2 (μ.prod ν)) :
    MemLp (sliceCoefficient u f) 2 ν := by
  have hm : StronglyMeasurable (sliceCoefficient u f) :=
    (show Continuous (fun z : Lp ℂ 2 μ => inner ℂ u z) from
      continuous_const.inner continuous_id).comp_stronglyMeasurable
        (THW008.sliceL2_stronglyMeasurable μ (Lp.stronglyMeasurable f))
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply ((THW008.sliceL2_integrable_norm_sq μ ν
    (Lp.stronglyMeasurable f) (Lp.memLp f)).const_mul (‖u‖ ^ 2)).mono'
      ((show Continuous (fun z : ℂ => ‖z‖ ^ 2) by fun_prop).comp_aestronglyMeasurable
        hm.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => by
    simpa only [sliceCoefficient, norm_pow, norm_norm, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg (inner ℂ u (THW008.sliceL2 μ f y)))
        (norm_inner_le_norm (𝕜 := ℂ) u (THW008.sliceL2 μ f y)) 2

def coefficientVector (u : Lp ℂ 2 μ) (f : Lp ℂ 2 (μ.prod ν)) : Lp ℂ 2 ν :=
  (sliceCoefficient_memLp u f).toLp (sliceCoefficient u f)

theorem coefficientVector_pair (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν)
    (f : Lp ℂ 2 (μ.prod ν)) :
    inner ℂ v (coefficientVector u f) = inner ℂ (tensorVector u v) f := by
  have he : (fun Z : X × Y => inner ℂ (tensorVector u v Z) (f Z)) =ᵐ[μ.prod ν]
      (fun Z => star (v Z.2) * inner ℂ (u Z.1) (f Z)) := by
    filter_upwards [tensorVector_coe u v] with Z hZ
    rw [hZ]
    simp only [RCLike.inner_apply, map_mul, starRingEnd_apply]
    ring
  have hi : Integrable (fun Z : X × Y => star (v Z.2) * inner ℂ (u Z.1) (f Z))
      (μ.prod ν) := (L2.integrable_inner (tensorVector u v) f).congr he
  rw [L2.inner_def, L2.inner_def, integral_congr_ae he, integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [(sliceCoefficient_memLp u f).coeFn_toLp,
    THW008.sliceL2_memLp_ae μ ν (Lp.stronglyMeasurable f) (Lp.memLp f)] with y hy hfy
  change coefficientVector u f y = sliceCoefficient u f y at hy
  rw [hy]
  change inner ℂ (v y) (inner ℂ u (THW008.sliceL2 μ f y)) = _
  rw [L2.inner_def]
  simp only [RCLike.inner_apply]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [THW008.sliceL2_coe μ hfy] with x hx
  rw [hx]
  simp only [starRingEnd_apply]
  ring

theorem tensorVector_total {I J : Type*} [Countable I]
    (a : HilbertBasis I ℂ (Lp ℂ 2 μ)) (b : HilbertBasis J ℂ (Lp ℂ 2 ν)) :
    (Submodule.span ℂ (Set.range (fun q : I × J => tensorVector (a q.1) (b q.2))))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  have hcoeff (i : I) : coefficientVector (a i) f = 0 := by
    apply b.repr.injective
    ext j
    have hh := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (i, j))) hf
    simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply,
      coefficientVector_pair] using hh
  have hs : ∀ᵐ y ∂ν, ∀ i : I, inner ℂ (a i) (THW008.sliceL2 μ f y) = 0 := by
    apply ae_all_iff.mpr
    intro i
    have he := (sliceCoefficient_memLp (a i) f).coeFn_toLp
    rw [show (sliceCoefficient_memLp (a i) f).toLp (sliceCoefficient (a i) f) = 0 from hcoeff i]
      at he
    filter_upwards [he, Lp.coeFn_zero ℂ 2 ν] with y hy hz
    exact hy.symm.trans hz
  have hz : ∀ᵐ y ∂ν, THW008.sliceL2 μ f y = 0 := by
    filter_upwards [hs] with y hy
    apply a.repr.injective
    ext i
    simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply, a.repr_apply_apply] using hy i
  have hn : ‖f‖ ^ 2 = 0 := by
    rw [OAI.IndicatorStrong.norm_sq_integral,
      ← THW008.sliceL2_integral_norm_sq μ ν (Lp.stronglyMeasurable f) (Lp.memLp f)]
    calc
      _ = ∫ _ : Y, (0 : ℝ) ∂ν := integral_congr_ae (hz.mono fun y hy => by simp [hy])
      _ = 0 := integral_zero _ _
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

def tensorBasis {I J : Type*} [Countable I]
    (a : HilbertBasis I ℂ (Lp ℂ 2 μ)) (b : HilbertBasis J ℂ (Lp ℂ 2 ν)) :
    HilbertBasis (I × J) ℂ (Lp ℂ 2 (μ.prod ν)) :=
  HilbertBasis.mkOfOrthogonalEqBot (tensorVector_orthonormal a b) (tensorVector_total a b)

theorem tensorBasis_coe {I J : Type*} [Countable I]
    (a : HilbertBasis I ℂ (Lp ℂ 2 μ)) (b : HilbertBasis J ℂ (Lp ℂ 2 ν)) (q : I × J) :
    tensorBasis a b q =ᵐ[μ.prod ν] fun Z => a q.1 Z.1 * b q.2 Z.2 := by
  simpa only [tensorBasis, HilbertBasis.coe_mkOfOrthogonalEqBot] using
    tensorVector_coe (a q.1) (b q.2)

end SFLean.Full.W.RESID14
