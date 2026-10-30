module

public import SFLean.W.RESID14.Tensor
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID323

theorem mem_closedSpan_of_separating {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Submodule ℂ H) (hP : IsClosed (P : Set H)) (e : I → H)
    (he : ∀ i, e i ∈ P)
    (hsep : ∀ f ∈ P, (∀ i, inner ℂ (e i) f = 0) → f = 0)
    {f : H} (hf : f ∈ P) :
    f ∈ closure (Submodule.span ℂ (range e) : Set H) := by
  let K := (Submodule.span ℂ (range e)).topologicalClosure
  have hKP : K ≤ P := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact he i)) hP
  have hr : f - K.starProjection f = 0 := by
    apply hsep _ (P.sub_mem hf (hKP (K.starProjection_apply_mem f)))
    intro i
    exact (Submodule.mem_orthogonal _ _).mp (K.sub_starProjection_mem_orthogonal f)
      (e i) (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i)))
  have heq : f = K.starProjection f := sub_eq_zero.mp hr
  rw [heq]
  exact K.starProjection_apply_mem f

theorem tensor_separates_supported
    {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    [MeasureTheory.IsSeparable μ] [Countable I]
    (A : Set X) (B : Set Y)
    (e : I → Lp ℂ 2 μ) (b : J → Lp ℂ 2 ν)
    (he : ∀ f : Lp ℂ 2 μ,
      (∀ᵐ x ∂μ, x ∉ A → f x = 0) → (∀ i, inner ℂ (e i) f = 0) → f = 0)
    (hb : ∀ f : Lp ℂ 2 ν,
      (∀ᵐ y ∂ν, y ∉ B → f y = 0) → (∀ j, inner ℂ (b j) f = 0) → f = 0)
    (f : Lp ℂ 2 (μ.prod ν))
    (hf : ∀ᵐ z ∂μ.prod ν, z ∉ A ×ˢ B → f z = 0)
    (horth : ∀ i j, inner ℂ (RESID14.tensorVector (e i) (b j)) f = 0) : f = 0 := by
  have hs : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, (x, y) ∉ A ×ˢ B → f (x, y) = 0 :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf)
  have hcoeff (i : I) : RESID14.coefficientVector (e i) f = 0 := by
    apply hb
    · filter_upwards [hs, (RESID14.sliceCoefficient_memLp (e i) f).coeFn_toLp,
        THW008.sliceL2_memLp_ae μ ν (Lp.stronglyMeasurable f) (Lp.memLp f)]
        with y hy hcy hfy
      intro hyB
      have hz : THW008.sliceL2 μ f y = 0 := by
        apply Lp.ext
        filter_upwards [THW008.sliceL2_coe μ hfy, hy, Lp.coeFn_zero ℂ 2 μ]
          with x hx hxy hz
        rw [hx, hz]
        exact hxy (by simp [hyB])
      change RESID14.coefficientVector (e i) f y =
        RESID14.sliceCoefficient (e i) f y at hcy
      rw [hcy]
      simp only [RESID14.sliceCoefficient, hz, inner_zero_right]
    · intro j
      rw [RESID14.coefficientVector_pair]
      exact horth i j
  have hall : ∀ᵐ y ∂ν, ∀ i, inner ℂ (e i) (THW008.sliceL2 μ f y) = 0 := by
    apply ae_all_iff.mpr
    intro i
    have hc := (RESID14.sliceCoefficient_memLp (e i) f).coeFn_toLp
    rw [show (RESID14.sliceCoefficient_memLp (e i) f).toLp
      (RESID14.sliceCoefficient (e i) f) = 0 from hcoeff i] at hc
    filter_upwards [hc, Lp.coeFn_zero ℂ 2 ν] with y hy hz
    exact hy.symm.trans hz
  have hzero : ∀ᵐ y ∂ν, THW008.sliceL2 μ f y = 0 := by
    filter_upwards [hs, hall,
      THW008.sliceL2_memLp_ae μ ν (Lp.stronglyMeasurable f) (Lp.memLp f)]
      with y hy hiy hfy
    apply he _ ?_ hiy
    filter_upwards [hy, THW008.sliceL2_coe μ hfy] with x hx hfx
    intro hxA
    rw [hfx]
    exact hx (by simp [hxA])
  have hn : ‖f‖ ^ 2 = 0 := by
    rw [OAI.IndicatorStrong.norm_sq_integral,
      ← THW008.sliceL2_integral_norm_sq μ ν (Lp.stronglyMeasurable f) (Lp.memLp f)]
    calc
      _ = ∫ _ : Y, (0 : ℝ) ∂ν := integral_congr_ae (hzero.mono fun y hy => by simp [hy])
      _ = 0 := integral_zero _ _
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

end SFLean.Full.W.RESID323
