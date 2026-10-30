module

public import SFLean.W.RESID323.SupportedProduct
public import SFLean.W.RESID323.Support
public import SFLean.W.RESID14.Hilbert

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID407S

section Product
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
  [MeasureTheory.IsSeparable μ]

theorem eq_zero_of_tensor_pairings (f : Lp ℂ 2 (μ.prod ν))
    (hf : ∀ u : Lp ℂ 2 μ, ∀ w : Lp ℂ 2 ν,
      inner ℂ (RESID14.tensorVector u w) f = 0) : f = 0 := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨I, a, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  obtain ⟨J, b, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 ν)
  let := THX006.hilbertBasis_index_countable a
  apply RESID323.tensor_separates_supported univ univ a b ?_ ?_ f (by simp) (by
    intro i j; exact hf _ _)
  · intro u _ hu
    apply a.repr.injective
    ext i
    simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply, a.repr_apply_apply] using hu i
  · intro w _ hw
    apply b.repr.injective
    ext j
    simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply] using hw j

theorem tensor_mem_closedSpan {I J : Type*}
    (e : I → Lp ℂ 2 μ) (b : J → Lp ℂ 2 ν) (F : Lp ℂ 2 (μ.prod ν))
    (hleft : ∀ u ∈ (Submodule.span ℂ (range e)).topologicalClosureᗮ,
      ∀ w : Lp ℂ 2 ν, inner ℂ (RESID14.tensorVector u w) F = 0)
    (hright : ∀ u : Lp ℂ 2 μ,
      ∀ w ∈ (Submodule.span ℂ (range b)).topologicalClosureᗮ,
        inner ℂ (RESID14.tensorVector u w) F = 0) :
    F ∈ (Submodule.span ℂ (range (fun q : I × J =>
      RESID14.tensorVector (e q.1) (b q.2)))).topologicalClosure := by
  let A := (Submodule.span ℂ (range e)).topologicalClosure
  let B := (Submodule.span ℂ (range b)).topologicalClosure
  let K := (Submodule.span ℂ (range (fun q : I × J =>
    RESID14.tensorVector (e q.1) (b q.2)))).topologicalClosure
  have he (i : I) : e i ∈ A :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i))
  have hb (j : J) : b j ∈ B :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self j))
  have hK (u : Lp ℂ 2 μ) (w : Lp ℂ 2 ν)
      (hz : u ∈ Aᗮ ∨ w ∈ Bᗮ) :
      K ≤ (innerSL ℂ (RESID14.tensorVector u w)).ker := by
    apply Submodule.topologicalClosure_minimal _ ?_ (innerSL ℂ _).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    change inner ℂ (RESID14.tensorVector u w) (RESID14.tensorVector (e i) (b j)) = 0
    rw [RESID14.tensorVector_inner]
    rcases hz with hu | hw
    · rw [inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal _ _).mp hu _ (he i)), zero_mul]
    · rw [inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal _ _).mp hw _ (hb j)), mul_zero]
  let f := F - K.starProjection F
  have hfl : ∀ u ∈ Aᗮ, ∀ w : Lp ℂ 2 ν,
      inner ℂ (RESID14.tensorVector u w) f = 0 := by
    intro u hu w
    have hk : inner ℂ (RESID14.tensorVector u w) (K.starProjection F) = 0 :=
      hK u w (Or.inl hu) (K.starProjection_apply_mem F)
    rw [show f = F - K.starProjection F from rfl, inner_sub_right, hleft u hu w, hk, sub_self]
  have hfr : ∀ u : Lp ℂ 2 μ, ∀ w ∈ Bᗮ,
      inner ℂ (RESID14.tensorVector u w) f = 0 := by
    intro u w hw
    have hk : inner ℂ (RESID14.tensorVector u w) (K.starProjection F) = 0 :=
      hK u w (Or.inr hw) (K.starProjection_apply_mem F)
    rw [show f = F - K.starProjection F from rfl, inner_sub_right, hright u w hw, hk, sub_self]
  have horth (i : I) (j : J) :
      inner ℂ (RESID14.tensorVector (e i) (b j)) f = 0 :=
    (Submodule.mem_orthogonal _ _).mp (K.sub_starProjection_mem_orthogonal F) _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self (i,j))))
  have hcoeff (i : I) : RESID14.coefficientVector (e i) f = 0 := by
    apply RESID323.closedSpan_separates b _ ?_ (fun j => by
      rw [RESID14.coefficientVector_pair]; exact horth i j)
    change RESID14.coefficientVector (e i) f ∈ B
    rw [← B.orthogonal_orthogonal]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    rw [RESID14.coefficientVector_pair]
    exact hfr _ w hw
  have hfzero : f = 0 := by
    apply eq_zero_of_tensor_pairings
    intro u w
    have hA : A ≤ ((innerSL ℂ f).comp (THW079.tensorRight w)).ker := by
      apply Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change inner ℂ f (RESID14.tensorVector (e i) w) = 0
      apply inner_eq_zero_symm.mpr
      rw [← RESID14.coefficientVector_pair, hcoeff, inner_zero_right]
    have hproj : inner ℂ (RESID14.tensorVector (A.starProjection u) w) f = 0 :=
      inner_eq_zero_symm.mpr (hA (A.starProjection_apply_mem u))
    have hrest := hfl _ (A.sub_starProjection_mem_orthogonal u) w
    have heq : u = A.starProjection u + (u - A.starProjection u) := by abel
    change inner ℂ (THW079.tensorRight w u) f = 0
    rw [heq, map_add, inner_add_left]
    exact (congrArg₂ (· + ·) hproj hrest).trans (add_zero 0)
  have hF : F = K.starProjection F := sub_eq_zero.mp hfzero
  rw [hF]
  exact K.starProjection_apply_mem F

end Product
end SFLean.Full.W.RESID407S
