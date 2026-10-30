module

public import SFLean.Full.Thermal.Energy.States
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW005

open SFLean.Full.Thermal.Energy

lemma particleSum_measurable {j : ℕ} {W : Point → ℝ} (hW : Measurable W) :
    Measurable (particleSum (j := j) W) := by
  exact Finset.measurable_sum _ fun i _ => hW.comp (measurable_pi_apply i)

lemma particleSum_bounds {j : ℕ} {W : Point → ℝ} {M : ℝ}
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ M) (X : Config j) :
    0 ≤ particleSum W X ∧ particleSum W X ≤ (j : ℝ) * M := by
  constructor
  · exact Finset.sum_nonneg fun i _ => (hW (X i)).1
  · simpa [particleSum] using
      Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin j) _ => (hW (X i)).2)

lemma potential_integrable {g : Geometry} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) (u : Jet g j) :
    Integrable (fun X => particleSum W X * ‖u.1 X‖ ^ 2) (configLaw g j) := by
  obtain ⟨hWm, M, _, hM⟩ := hW
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.1)).mp
    (Lp.memLp u.1)
  apply hu.bdd_mul (particleSum_measurable hWm).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (particleSum_bounds hM X).1]
    exact (particleSum_bounds hM X).2

lemma fieldPair_integrable {g : Geometry} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) (v u : Jet g j) :
    Integrable (fun X => (particleSum W X : ℂ) * star (v.1 X) * u.1 X)
      (configLaw g j) := by
  obtain ⟨hWm, M, _, hM⟩ := hW
  have huv : Integrable (fun X => star (v.1 X) * u.1 X) (configLaw g j) := by
    simpa [RCLike.inner_apply, mul_comm] using L2.integrable_inner (𝕜 := ℂ) v.1 u.1
  have h := huv.bdd_mul ((particleSum_measurable hWm).complex_ofReal.aestronglyMeasurable)
    (c := (j : ℝ) * M) (Filter.Eventually.of_forall fun X => by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (particleSum_bounds hM X).1]
      exact (particleSum_bounds hM X).2)
  simpa only [mul_assoc] using h

lemma formPair_self {g : Geometry} {j : ℕ} (W : Point → ℝ) (u : Jet g j) :
    formPair W u u = (fieldEnergy W u : ℂ) := by
  unfold formPair fieldEnergy kinetic potential
  push_cast
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    exact inner_self_eq_norm_sq_to_K _
  · rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun X => by
      dsimp only
      rw [mul_assoc, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_pow]

lemma formPair_add_right {g : Geometry} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) (v u w : Jet g j) :
    formPair W v (u + w) = formPair W v u + formPair W v w := by
  have h : (∫ X, (particleSum W X : ℂ) * star (v.1 X) * (u + w).1 X
      ∂configLaw g j) =
      (∫ X, (particleSum W X : ℂ) * star (v.1 X) * u.1 X ∂configLaw g j) +
      ∫ X, (particleSum W X : ℂ) * star (v.1 X) * w.1 X ∂configLaw g j := by
    rw [← integral_add (fieldPair_integrable hW v u) (fieldPair_integrable hW v w)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u.1 w.1] with X hX
    simp only [Prod.fst_add, hX, mul_add, Pi.add_apply]
  simp only [formPair, Prod.snd_add, Pi.add_apply, inner_add_right, Finset.sum_add_distrib, h]
  ring

lemma formPair_smul_right {g : Geometry} {j : ℕ} (W : Point → ℝ)
    (c : ℂ) (v u : Jet g j) : formPair W v (c • u) = c * formPair W v u := by
  have h : (∫ X, (particleSum W X : ℂ) * star (v.1 X) * (c • u).1 X
      ∂configLaw g j) =
      c * ∫ X, (particleSum W X : ℂ) * star (v.1 X) * u.1 X ∂configLaw g j := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u.1] with X hX
    simp only [Prod.smul_fst, hX, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [formPair, Prod.smul_snd, Pi.smul_apply, inner_smul_right, h,
    ← Finset.mul_sum]
  ring

lemma formPair_zero_right {g : Geometry} {j : ℕ} (W : Point → ℝ) (v : Jet g j) :
    formPair W v 0 = 0 := by
  simpa using formPair_smul_right W 0 v 0

lemma formPair_sum_right {ι : Type*} {g : Geometry} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) (s : Finset ι) (v : Jet g j) (u : ι → Jet g j) :
    formPair W v (∑ i ∈ s, u i) = ∑ i ∈ s, formPair W v (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formPair_zero_right]
  | @insert i s hi ih => simp [hi, formPair_add_right hW, ih]

end SFLean.Full.W.THW005
