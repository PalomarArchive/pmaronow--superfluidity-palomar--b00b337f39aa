module

public import SFLean.W.THW005.MinmaxUpper
public import SFLean.W.THW021.ScalarInjectivity

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THX001

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW005

lemma formPair_star {g : Geometry} {j : ℕ} (W : Point → ℝ) (v u : Jet g j) :
    formPair W v u = star (formPair W u v) := by
  unfold formPair
  rw [star_sub, star_sum]
  simp only [Complex.star_def]
  rw [← integral_conj]
  congr 1
  · exact Finset.sum_congr rfl fun p _ => (inner_conj_symm _ _).symm
  · apply integral_congr_ae
    exact Eventually.of_forall fun X => by
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
      ring

lemma scalar_integral_norm_sq {g : Geometry} {j : ℕ} (u : Scalar g j) :
    (∫ X, ‖u X‖ ^ 2 ∂configLaw g j) = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

lemma potential_le {g : Geometry} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) {M : ℝ} (hM : ∀ x, W x ≤ M) (u : Jet g j) :
    potential W u ≤ (j : ℝ) * M * ‖u.1‖ ^ 2 := by
  have hu := (Lp.memLp u.1).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  calc
    potential W u ≤ ∫ X, ((j : ℝ) * M) * ‖u.1 X‖ ^ 2 ∂configLaw g j := by
      apply integral_mono (potential_integrable hW u) (hu.const_mul _)
      intro X
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa [particleSum] using
        Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin j) _ => hM (X i))
    _ = (j : ℝ) * M * ‖u.1‖ ^ 2 := by
      rw [integral_const_mul, scalar_integral_norm_sq]

lemma shifted_energy_nonneg {g : Geometry} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) {M : ℝ} (hM : ∀ x, W x ≤ M) (u : Jet g j) :
    0 ≤ fieldEnergy W u + ((j : ℝ) * M) * ‖u.1‖ ^ 2 := by
  have hp := potential_le hW hM u
  have hk := kinetic_nonneg u
  unfold fieldEnergy
  linarith

lemma form_scalar_injOn (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    Set.InjOn Prod.fst (formDomain g r j O b) := by
  intro u hu v hv he
  have hs : u - v ∈ formDomain g r j O b :=
    (domainSubmodule g r j O b).sub_mem hu hv
  have hz := SFLean.Full.W.THW021.form_derivative_zero_of_scalar_zero
    g r j O b (u - v) hs (by simp only [Prod.fst_sub, he, sub_self])
  exact Prod.ext he (sub_eq_zero.mp hz)

end SFLean.Full.W.THX001
