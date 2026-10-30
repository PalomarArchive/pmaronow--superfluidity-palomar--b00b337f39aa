module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

@[expose] public section

/-! Products of rank-one kernels and continuous pairing of their L² sums. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Topology

namespace SFLean.Full.W.WRX023

theorem inner_rankOne {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] (f g : Lp ℂ 2 (μ.prod μ))
    (a b c d : Lp ℂ 2 μ) (r s : ℂ)
    (hf : (fun z => f z) =ᵐ[μ.prod μ] fun z => r * a z.1 * star (b z.2))
    (hg : (fun z => g z) =ᵐ[μ.prod μ] fun z => s * c z.1 * star (d z.2)) :
    inner ℂ f g = star r * s * inner ℂ a c * inner ℂ d b := by
  rw [L2.inner_def]
  calc
    _ = ∫ z, (star r * s) *
        ((c z.1 * star (a z.1)) * (b z.2 * star (d z.2))) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [hf, hg] with z hz hz'
      simp only [hz, hz', RCLike.inner_apply, starRingEnd_apply, star_mul, star_star]
      ring
    _ = (star r * s) *
        ((∫ x, c x * star (a x) ∂μ) * (∫ y, b y * star (d y) ∂μ)) := by
      rw [integral_const_mul, integral_prod_mul
        (fun x => c x * star (a x)) (fun y => b y * star (d y))]
    _ = _ := by
      simp only [L2.inner_def, RCLike.inner_apply, starRingEnd_apply]
      ring

theorem expansion_pairing {α I : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] (e : I → Lp ℂ 2 μ) (r : I → ℝ)
    (he : Orthonormal ℂ e) (V : Lp ℂ 2 μ → Lp ℂ 2 μ)
    (T : Lp ℂ 2 (μ.prod μ) →L[ℂ] Lp ℂ 2 (μ.prod μ))
    (terms : I → Lp ℂ 2 (μ.prod μ)) (K : Lp ℂ 2 (μ.prod μ))
    (ht : ∀ i, (fun z => terms i z) =ᵐ[μ.prod μ]
      fun z => (r i : ℂ) * e i z.1 * star (e i z.2))
    (hT : ∀ i, (fun z => T (terms i) z) =ᵐ[μ.prod μ]
      fun z => (r i : ℂ) * e i z.1 * star (V (e i) z.2))
    (hs : HasSum terms K) :
    HasSum (fun i => (r i : ℂ) ^ 2 * inner ℂ (e i) (V (e i)))
      (inner ℂ (T K) K) := by
  classical
  have hinner (i j : I) : inner ℂ (T (terms i)) (terms j) =
      if j = i then (r i : ℂ) ^ 2 * inner ℂ (e i) (V (e i)) else 0 := by
    rw [inner_rankOne _ _ _ _ _ _ _ _ (hT i) (ht j)]
    by_cases hij : j = i
    · subst j
      simp [he.norm_eq_one, pow_two]
    · simp [orthonormal_iff_ite.mp he, hij, Ne.symm hij]
  have hcoeff (i : I) : inner ℂ (T (terms i)) K =
      (r i : ℂ) ^ 2 * inner ℂ (e i) (V (e i)) := by
    have h := hs.mapL (innerSL ℂ (T (terms i)))
    simp only [innerSL_apply_apply, hinner] at h
    exact h.unique (hasSum_ite_eq i _)
  have h := (hs.mapL T).mapL (innerSLFlip ℂ K)
  simpa only [innerSLFlip_apply_apply, hcoeff] using h

end SFLean.Full.W.WRX023
