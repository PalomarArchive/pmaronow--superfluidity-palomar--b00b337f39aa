module

public import SFLean.Full.Magnetic.ConcavityNodes
public import SFLean.W.OPW018.Rotating

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.MGX031

open SFLean.Full.Operators
open SFLean.Full.Magnetic hiding R3

theorem angularPair_smul_field {N : ℕ} (r : ℝ) (field center : R3)
    (v u : ContainerJet N) :
    angularPair (r • field) center v u = (r : ℂ) * angularPair field center v u := by
  simp only [SFLean.Full.W.OPW018.angularPair_eq_integral]
  have he : angularIntegrand (r • field) center v u =
      fun X => (r : ℂ) * angularIntegrand field center v u X := by
    funext X
    simp only [angularIntegrand, cross3, WithLp.ofLp_smul, map_smul,
      WithLp.ofLp_toLp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  rw [he, integral_const_mul]

theorem angularPair_add_field {N : ℕ} (x y center : R3) (v u : ContainerJet N)
    (hx : Integrable (angularIntegrand x center v u) (ambientLaw N))
    (hy : Integrable (angularIntegrand y center v u) (ambientLaw N)) :
    angularPair (x + y) center v u = angularPair x center v u + angularPair y center v u := by
  simp only [SFLean.Full.W.OPW018.angularPair_eq_integral]
  have he : angularIntegrand (x + y) center v u =
      fun X => angularIntegrand x center v u X + angularIntegrand y center v u X := by
    funext X
    simp only [angularIntegrand, cross3, WithLp.ofLp_add, map_add,
      WithLp.ofLp_toLp, LinearMap.add_apply, Pi.add_apply, Complex.ofReal_add, add_mul,
      Finset.sum_add_distrib, mul_add]
  rw [he, integral_add hx hy]

theorem angularPair_zero_field {N : ℕ} (center : R3) (v u : ContainerJet N) :
    angularPair 0 center v u = 0 := by
  simpa only [zero_smul, Complex.ofReal_zero, zero_mul] using
    angularPair_smul_field 0 (0 : R3) center v u

theorem angularPair_coordinates {g : Gas} (hg : ValidGas g)
    (hint : N20AngularIntegrabilityStatement) (center field : R3)
    {u : ContainerJet g.N} (hu : u ∈ gasDomain g) :
    (angularPair field center u u).re =
      ∑ i : Fin 3, field i *
        (angularPair (EuclideanSpace.basisFun (Fin 3) ℝ i) center u u).re := by
  let A : R3 →ₗ[ℝ] ℂ :=
    { toFun := fun x => angularPair x center u u
      map_add' := fun x y => angularPair_add_field x y center u u
        (hint g hg center x u hu u hu).1 (hint g hg center y u hu u hu).1
      map_smul' := fun r x => by
        simpa only [Complex.real_smul, smul_eq_mul, RingHom.id_apply] using
          angularPair_smul_field r x center u u }
  have he : field = ∑ i : Fin 3, field i • EuclideanSpace.basisFun (Fin 3) ℝ i := by
    simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr field).symm
  change (A field).re = _
  conv_lhs => rw [he, map_sum]
  simp only [map_smul, Complex.re_sum, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem exists_unit_field (field : R3) :
    ∃ n : R3, ∃ r : ℝ, ‖n‖ = 1 ∧ field = r • n := by
  by_cases hf : field = 0
  · refine ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, 0, ?_, ?_⟩
    · simp
    · simp [hf]
  · refine ⟨‖field‖⁻¹ • field, ‖field‖, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hf), one_smul]

theorem rotatingVectorEnergy_smul (center n : R3) (r : ℝ) {N : ℕ} :
    rotatingVectorEnergy (N := N) center (r • n) = rotating n center r := by
  funext u
  simp [rotatingVectorEnergy, rotating, angularPair_smul_field]

theorem rotatingVectorPair_smul (center n : R3) (r : ℝ) {N : ℕ} :
    rotatingVectorPair (N := N) center (r • n) = rotatingPair n center r := by
  funext v u
  simp [rotatingVectorPair, rotatingPair, angularPair_smul_field]

end SFLean.Full.W.MGX031
