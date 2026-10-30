module

public import SFLean.W.THW018.Symmetry
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval
public import SFLean.W.THW008.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL68
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW018

theorem reindexScalar_comp (g : Geometry) (j : ℕ)
    (π τ : Equiv.Perm (Fin j)) (f : Scalar g j) :
    reindexScalar g j π (reindexScalar g j τ f) = reindexScalar g j (π * τ) f := by
  change Lp.compMeasurePreserving _ (reindex_measurePreserving g j π)
    (Lp.compMeasurePreserving _ (reindex_measurePreserving g j τ) f) = _
  rw [← Lp.compMeasurePreserving_comp_apply]
  rfl

theorem symmetrizeScalar_invariant (g : Geometry) (j : ℕ)
    (π : Equiv.Perm (Fin j)) (f : Scalar g j) :
    reindexScalar g j π (symmetrizeScalar g j f) = symmetrizeScalar g j f := by
  simp only [symmetrizeScalar_apply, map_smul, map_sum, reindexScalar_comp]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun τ => reindexScalar g j τ f)

theorem symmetrizeScalar_inner_self (g : Geometry) (j : ℕ) (f : Scalar g j) :
    inner ℂ f (symmetrizeScalar g j f) =
      inner ℂ (symmetrizeScalar g j f) (symmetrizeScalar g j f) := by
  have hi (π : Equiv.Perm (Fin j)) :
      inner ℂ (reindexScalar g j π f) (symmetrizeScalar g j f) =
        inner ℂ f (symmetrizeScalar g j f) := by
    simpa only [symmetrizeScalar_invariant] using
      (reindexScalar g j π).inner_map_map f (symmetrizeScalar g j f)
  have h := congrArg (fun v : Scalar g j => inner ℂ v (symmetrizeScalar g j f))
    (symmetrizeScalar_apply g j f)
  simp only [inner_smul_left, sum_inner, hi, Finset.sum_const, Finset.card_univ] at h
  have hc : (Fintype.card (Equiv.Perm (Fin j)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simpa [map_inv₀, ← Nat.cast_smul_eq_nsmul ℂ, hc] using h.symm

theorem symmetrizeScalar_norm_sq (g : Geometry) (j : ℕ) (f : Scalar g j) :
    ‖symmetrizeScalar g j f‖ ^ 2 =
      (Nat.factorial j : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin j), (inner ℂ f (reindexScalar g j π f)).re := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    RCLike.re_eq_complex_re, ← symmetrizeScalar_inner_self,
    symmetrizeScalar_apply, inner_smul_right, inner_sum]
  simp [Complex.mul_re, Complex.inv_re, Complex.inv_im, Fintype.card_perm]

theorem symmetrizeScalar_ennreal (g : Geometry) (j : ℕ) (f : Scalar g j)
    (hn : ∀ π : Equiv.Perm (Fin j), 0 ≤ (inner ℂ f (reindexScalar g j π f)).re) :
    ENNReal.ofReal (‖symmetrizeScalar g j f‖ ^ 2) =
      ENNReal.ofReal ((Nat.factorial j : ℝ)⁻¹) *
        ∑ π : Equiv.Perm (Fin j), ENNReal.ofReal
          ((inner ℂ f (reindexScalar g j π f)).re) := by
  rw [symmetrizeScalar_norm_sq, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun π _ => hn π)]

theorem integrated_carrier_parseval (g : Geometry) (j : ℕ)
    (S : Submodule ℂ (Scalar g j)) (e : HilbertBasis ℕ ℂ S)
    (F : Config j → Scalar g j) (w : ℕ → ℂ)
    (hS : ∀ᵐ X ∂configLaw g j, F X ∈ S)
    (hc : ∀ k, ∀ᵐ X ∂configLaw g j,
      inner ℂ (F X) (e k : Scalar g j) = w k * (e k : Scalar g j) X) :
    (∫⁻ X, ENNReal.ofReal (‖F X‖ ^ 2) ∂configLaw g j) =
      ∑' k, ENNReal.ofReal (‖w k‖ ^ 2) := by
  classical
  let := THW008.configLaw_sigmaFinite g j
  let G (X : Config j) : Scalar g j := if F X ∈ S then F X else 0
  have hG (X : Config j) : G X ∈ S := by
    dsimp only [G]
    split_ifs with h
    · exact h
    · exact S.zero_mem
  have hGF : ∀ᵐ X ∂configLaw g j, G X = F X := by
    filter_upwards [hS] with X hX
    simp [G, hX]
  have hcoeff (k : ℕ) : ∀ᵐ X ∂configLaw g j,
      inner ℂ ((Lp.memLp (G X)).toLp (G X)) (e k : Scalar g j) =
        w k * (e k : Scalar g j) X := by
    simp only [Lp.toLp_coeFn]
    filter_upwards [hGF, hc k] with X hX hC
    simpa only [hX] using hC
  have ht := SFLean.Full.Contrib.CC01.HalfTrace.kernelTrace (μ := configLaw g j)
    S e (fun X Y => G X Y) w (fun X => Lp.memLp (G X))
    (fun X => by simpa only [Lp.toLp_coeFn] using hG X) hcoeff
  rw [← ht]
  apply lintegral_congr_ae
  filter_upwards [hGF] with X hX
  rw [SFLean.Full.Contrib.CC01.HalfTrace.integral_sq_norm _ (Lp.memLp (G X)),
    Lp.toLp_coeFn, hX]

end SFLean.Full.W.CCAL68
