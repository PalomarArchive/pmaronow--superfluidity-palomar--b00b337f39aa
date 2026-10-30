module

public import SFLean.W.RESID14.Hilbert
public import SFLean.W.RESID14.Tensor

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID14
open SFLean.Full.Entropy

variable {E I N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def basisEmbedding (a : HilbertBasis I ℂ E) (f : I ↪ N) : E →ₗᵢ[ℂ] Hilbert N :=
  ((coordinateBasis N).orthonormal.comp f f.injective).orthogonalFamily.linearIsometry.comp
    a.repr.toLinearIsometry

omit [CompleteSpace E] in
theorem basisEmbedding_basis (a : HilbertBasis I ℂ E) (f : I ↪ N) (i : I) :
    basisEmbedding a f (a i) = coordinateBasis N (f i) := by
  classical
  change ((coordinateBasis N).orthonormal.comp f f.injective).orthogonalFamily.linearIsometry
    (a.repr (a i)) = coordinateBasis N (f i)
  rw [a.repr_self]
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simp only [LinearIsometry.toSpanSingleton_apply, one_smul, Function.comp_apply]

theorem basisEmbedding_adjoint_hit (a : HilbertBasis I ℂ E) (f : I ↪ N) (i : I) :
    (basisEmbedding a f).toContinuousLinearMap.adjoint (coordinateBasis N (f i)) = a i := by
  rw [← basisEmbedding_basis a f i]
  exact congrArg (fun T : E →L[ℂ] E => T (a i)) (basisEmbedding a f).adjoint_comp_self

theorem basisEmbedding_adjoint_miss (a : HilbertBasis I ℂ E) (f : I ↪ N) (n : N)
    (hn : n ∉ Set.range f) :
    (basisEmbedding a f).toContinuousLinearMap.adjoint (coordinateBasis N n) = 0 := by
  classical
  apply a.repr.injective
  ext i
  simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, a.repr_apply_apply]
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (basisEmbedding a f (a i)) (coordinateBasis N n) = 0
  rw [basisEmbedding_basis]
  exact (coordinateBasis N).orthonormal.inner_eq_zero (fun hi => hn ⟨i, hi⟩)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

theorem tensorVector_zero_left (v : Lp ℂ 2 ν) : tensorVector (0 : Lp ℂ 2 μ) v = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [tensorVector_inner]
  simp

theorem tensorVector_zero_right (u : Lp ℂ 2 μ) : tensorVector u (0 : Lp ℂ 2 ν) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [tensorVector_inner]
  simp

theorem basisEmbedding_product_adjoint [MeasureTheory.IsSeparable μ]
    {J M : Type*} [Countable I] (a : HilbertBasis I ℂ (Lp ℂ 2 μ))
    (b : HilbertBasis J ℂ (Lp ℂ 2 ν)) (f : I ↪ N) (g : J ↪ M) (n : N) (m : M) :
    (basisEmbedding (tensorBasis a b) (f.prodMap g)).toContinuousLinearMap.adjoint
        (coordinateBasis (N × M) (n, m)) =
      tensorVector ((basisEmbedding a f).toContinuousLinearMap.adjoint (coordinateBasis N n))
        ((basisEmbedding b g).toContinuousLinearMap.adjoint (coordinateBasis M m)) := by
  classical
  by_cases hn : n ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hn
    by_cases hm : m ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hm
      rw [basisEmbedding_adjoint_hit a f, basisEmbedding_adjoint_hit b g]
      change (basisEmbedding (tensorBasis a b) (f.prodMap g)).toContinuousLinearMap.adjoint
        (coordinateBasis _ ((f.prodMap g) (i, j))) = _
      rw [basisEmbedding_adjoint_hit]
      simp only [tensorBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
    · have hpair : (f i, m) ∉ Set.range (f.prodMap g) := by
        rintro ⟨⟨k, l⟩, h⟩
        exact hm ⟨l, congrArg Prod.snd h⟩
      rw [basisEmbedding_adjoint_miss _ _ _ hpair, basisEmbedding_adjoint_miss b g m hm,
        tensorVector_zero_right]
  · have hpair : (n, m) ∉ Set.range (f.prodMap g) := by
      rintro ⟨⟨k, l⟩, h⟩
      exact hn ⟨k, congrArg Prod.fst h⟩
    rw [basisEmbedding_adjoint_miss _ _ _ hpair, basisEmbedding_adjoint_miss a f n hn,
      tensorVector_zero_left]

def pullbackEquiv (e : X ≃ᵐ Y) (h : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e h) (by
    intro u
    let hsym := MeasurePreserving.symm e h
    let v := Lp.compMeasurePreserving e.symm hsym u
    refine ⟨v, ?_⟩
    apply Lp.ext
    have hc := h.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hsym)
    filter_upwards [Lp.coeFn_compMeasurePreserving v h, hc] with x hx hy
    change Lp.compMeasurePreserving e h v x = u x
    rw [hx]
    change v (e x) = u x
    simpa only [v, Function.comp_apply, e.symm_apply_apply] using hy)

theorem pullbackEquiv_adjoint_coe (e : X ≃ᵐ Y) (h : MeasurePreserving e μ ν)
    (u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, (pullbackEquiv e h : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ).adjoint u (e x) = u x := by
  let S := pullbackEquiv e h
  have hc := Lp.coeFn_compMeasurePreserving (S.symm u) h
  change (S (S.symm u) : X → ℂ) =ᵐ[μ] (fun x => S.symm u (e x)) at hc
  rw [S.apply_symm_apply] at hc
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  filter_upwards [hc] with x hx
  change S.symm u (e x) = u x
  exact hx.symm

end SFLean.Full.W.RESID14
