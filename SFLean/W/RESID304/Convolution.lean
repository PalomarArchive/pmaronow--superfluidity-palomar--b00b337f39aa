module

public import SFLean.W.RESID304.Projection

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID304
open SFLean.Full.Thermal.Energy

variable {G : Type} [Group G] [Fintype G] {j : ℕ}

def average (φ : G →* Equiv.Perm (Fin j)) (K : Config j → Config j → ℝ)
    (X Y : Config j) : ℂ :=
  ((Fintype.card G : ℝ)⁻¹ * ∑ π : G, K X (THW079.permuteConfig (φ π) Y) : ℝ)

theorem row_memLp {g : Geometry} (φ : G →* Equiv.Perm (Fin j))
    (K : Config j → Config j → ℝ) (hK : Measurable (Function.uncurry K))
    (h0 : ∀ X Y, 0 ≤ K X Y) (X : Config j)
    (hLp : MemLp (average φ K X) 2 (configLaw g j)) :
    MemLp (fun Y => (K X Y : ℂ)) 2 (configLaw g j) := by
  have hs : MemLp (fun Y => ∑ π : G, K X (THW079.permuteConfig (φ π) Y))
      2 (configLaw g j) := by
    have he (Y : Config j) : (Fintype.card G : ℝ) * (average φ K X Y).re =
        ∑ π : G, K X (THW079.permuteConfig (φ π) Y) := by
      simp only [average, Complex.ofReal_re]
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
    convert hLp.re.const_mul (Fintype.card G : ℝ) using 1
    funext Y
    exact (he Y).symm
  apply (hs.mono' (hK.of_uncurry_left.aestronglyMeasurable) ?_).ofReal
  apply Filter.Eventually.of_forall
  intro Y
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 X Y)]
  have hi : K X (THW079.permuteConfig (φ 1) Y) ≤
      ∑ π : G, K X (THW079.permuteConfig (φ π) Y) :=
    Finset.single_le_sum (f := fun π => K X (THW079.permuteConfig (φ π) Y))
      (fun π _ => h0 X _) (Finset.mem_univ (1 : G))
  rw [map_one] at hi
  exact hi

theorem projection_row {g : Geometry} (φ : G →* Equiv.Perm (Fin j))
    (K : Config j → Config j → ℝ) (X : Config j) (f : Scalar g j)
    (hf : (f : Config j → ℂ) =ᵐ[configLaw g j] fun Y => (K X Y : ℂ)) :
    (projection g φ f : Config j → ℂ) =ᵐ[configLaw g j] average φ K X := by
  have hπ (π : G) :=
    (THW079.permuteConfig_preserving g (φ π)).quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [projection_ae g φ f, ae_all_iff.mpr hπ] with Y hY hperm
  rw [hY]
  simp only [average, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl (fun π _ => hperm π)

theorem convolution_inner {g : Geometry} (φ : G →* Equiv.Perm (Fin j))
    (K : Config j → Config j → ℝ)
    (hcol : ∀ (X Z : Config j) (π : G),
      K Z (THW079.permuteConfig (φ π) X) = K X (THW079.permuteConfig (φ π⁻¹) Z))
    (X : Config j) (π : G) (f : Scalar g j)
    (hf : (f : Config j → ℂ) =ᵐ[configLaw g j] fun Y => (K X Y : ℂ)) :
    (∫ Z, K X Z * K Z (THW079.permuteConfig (φ π) X) ∂configLaw g j) =
      (inner ℂ f (pullback g φ π⁻¹ f)).re := by
  have hc : (fun Z => (K Z (THW079.permuteConfig (φ π) X) : ℂ)) =ᵐ[configLaw g j]
      (pullback g φ π⁻¹ f : Config j → ℂ) := by
    filter_upwards [pullback_ae g φ π⁻¹ f,
      (THW079.permuteConfig_preserving g (φ π⁻¹)).quasiMeasurePreserving.ae_eq_comp hf]
      with Z hZ hfZ
    change f (THW079.permuteConfig (φ π⁻¹) Z) =
      (K X (THW079.permuteConfig (φ π⁻¹) Z) : ℂ) at hfZ
    rw [hZ, hfZ, hcol]
  have hi : (∫ Z, inner ℂ (f Z) (pullback g φ π⁻¹ f Z) ∂configLaw g j).re =
      ∫ Z, (inner ℂ (f Z) (pullback g φ π⁻¹ f Z)).re ∂configLaw g j := by
    simpa using (integral_re (L2.integrable_inner (𝕜 := ℂ) f (pullback g φ π⁻¹ f))).symm
  rw [L2.inner_def, hi]
  apply integral_congr_ae
  filter_upwards [hf, hc] with Z hZ hcZ
  rw [hZ, ← hcZ]
  simp [RCLike.inner_apply, mul_comm]

theorem average_convolution {g : Geometry} (φ : G →* Equiv.Perm (Fin j))
    (K : Config j → Config j → ℝ) (hK : Measurable (Function.uncurry K))
    (h0 : ∀ X Y, 0 ≤ K X Y)
    (hcol : ∀ (X Z : Config j) (π : G),
      K Z (THW079.permuteConfig (φ π) X) = K X (THW079.permuteConfig (φ π⁻¹) Z))
    (X : Config j) (hLp : MemLp (average φ K X) 2 (configLaw g j)) :
    (Fintype.card G : ℝ)⁻¹ *
        ∑ π : G, ∫ Z, K X Z * K Z (THW079.permuteConfig (φ π) X) ∂configLaw g j =
      ‖hLp.toLp (average φ K X)‖ ^ 2 := by
  let hf := row_memLp φ K hK h0 X hLp
  let f := hf.toLp (fun Y => (K X Y : ℂ))
  have he : hLp.toLp (average φ K X) = projection g φ f :=
    Lp.ext (hLp.coeFn_toLp.trans (projection_row φ K X f hf.coeFn_toLp).symm)
  rw [he, ← projection_norm_sq, projection_apply, inner_smul_right, inner_sum]
  have hs : ∑ π : G, inner ℂ f (pullback g φ π⁻¹ f) =
      ∑ π : G, inner ℂ f (pullback g φ π f) :=
    Equiv.sum_comp (Equiv.inv G) (fun π => inner ℂ f (pullback g φ π f))
  rw [← hs]
  simp_rw [convolution_inner φ K hcol X _ f hf.coeFn_toLp]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

end SFLean.Full.W.RESID304
