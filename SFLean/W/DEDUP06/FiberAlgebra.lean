module

public import SFLean.W.DEDUP06.Measure
public import SFLean.Full.Contrib.DEDUP06.Differential
public import SFLean.W.NIX027.FiberAlgebra

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate

namespace SFLean.Full.W.DEDUP06

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.DEDUP06

theorem normalizedOrbital_mass_bound {g : Geometry} {j : ℕ}
    (r : ℝ) (w : Orbital) (hw : orbitalValid g w) (X : Config j) :
    Integrable (fun y => normalizedOrbital g r w X y ^ 2) (pointLaw g) ∧
      (∫ y, normalizedOrbital g r w X y ^ 2 ∂pointLaw g) ≤ 1 := by
  refine ⟨THW036.normalizedOrbital_sq_integrable g r w hw X, ?_⟩
  have hm := THW036.fiberMass_nonneg g r w X
  have hs : Real.sqrt (fiberMass g r w X) ≤
      max (Real.sqrt (fiberMass g r w X)) (1/2) := le_max_left _ _
  have hp : 0 < max (Real.sqrt (fiberMass g r w X)) (1/2) := by
    linarith [le_max_right (Real.sqrt (fiberMass g r w X)) (1/2 : ℝ)]
  rw [THW036.normalizedOrbital_sq_integral]
  apply (div_le_one (sq_pos_of_pos hp)).2
  nlinarith [Real.sq_sqrt hm, Real.sqrt_nonneg (fiberMass g r w X)]

theorem old_coordinate_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (φ : α → ℝ) (d : α → ℂ) (u v : ℂ)
    (hφ : Integrable (fun y => φ y ^ 2) μ)
    (hd2 : Integrable (fun y => ‖d y‖ ^ 2) μ)
    (hcross : Integrable (fun y => (φ y : ℂ) * d y) μ)
    (hzero : (∫ y, (φ y : ℂ) * d y ∂μ) = 0) :
    Integrable (fun y => ‖(φ y : ℂ) * v + u * d y‖ ^ 2) μ ∧
    (∫ y, ‖(φ y : ℂ) * v + u * d y‖ ^ 2 ∂μ) =
      (∫ y, φ y ^ 2 ∂μ) * ‖v‖ ^ 2 + ‖u‖ ^ 2 * ∫ y, ‖d y‖ ^ 2 ∂μ := by
  have hc : Integrable (fun y => 2 * (conj v * u * ((φ y : ℂ) * d y)).re) μ := by
    simpa only [RCLike.re_eq_complex_re] using
      (hcross.const_mul (conj v * u)).re.const_mul 2
  have hre : (∫ y, (conj v * u * ((φ y : ℂ) * d y)).re ∂μ) =
      (∫ y, conj v * u * ((φ y : ℂ) * d y) ∂μ).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re (hcross.const_mul (conj v * u))
  have he : (fun y => ‖(φ y : ℂ) * v + u * d y‖ ^ 2) =
      fun y => φ y ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 * ‖d y‖ ^ 2 +
        2 * (conj v * u * ((φ y : ℂ) * d y)).re := by
    funext y
    simpa only [mul_one] using NIX027.old_coordinate_norm_sq u v (d y) 1 (φ y) (by simp)
  rw [he]
  refine ⟨((hφ.mul_const (‖v‖ ^ 2)).add (hd2.const_mul (‖u‖ ^ 2))).add hc, ?_⟩
  have hs := integral_add ((hφ.mul_const (‖v‖ ^ 2)).add (hd2.const_mul (‖u‖ ^ 2))) hc
  have hs' := integral_add (hφ.mul_const (‖v‖ ^ 2)) (hd2.const_mul (‖u‖ ^ 2))
  simp only [Pi.add_apply] at hs hs'
  rw [hs, hs', integral_mul_const, integral_const_mul, integral_const_mul,
    hre, integral_const_mul, hzero]
  simp

theorem sum_directions {j : ℕ} (f : Direction (j+1) → ℝ) :
    (∑ p, f p) = (∑ c : Fin 3, f (0,c)) +
      ∑ q : Direction j, f (q.1.succ,q.2) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  congr 1
  exact (Fintype.sum_prod_type (fun q : Direction j => f (q.1.succ,q.2))).symm

theorem fiber_energy_bound {g : Geometry} {j : ℕ} {r : ℝ} {w : Orbital}
    (hw : orbitalValid g w) (u : Jet g j) (v : Jet g (j+1)) (X : Config j)
    (hp : ∀ᵐ y ∂pointLaw g,
      (∀ c : Fin 3, v.2 (0,c) (Fin.cons y X) = u.1 X *
        derivative (j+1) (multiplier g r w) (0,c) (Fin.cons y X)) ∧
      ∀ q : Direction j, v.2 (q.1.succ,q.2) (Fin.cons y X) =
        (normalizedOrbital g r w X y : ℂ) * u.2 q X +
          u.1 X * derivative (j+1) (multiplier g r w) (q.1.succ,q.2) (Fin.cons y X))
    (hd : ∀ p : Direction (j+1), Integrable (fun y =>
      ‖derivative (j+1) (multiplier g r w) p (Fin.cons y X)‖^2) (pointLaw g))
    (ho : ∀ q : Direction j,
      Integrable (fun y => (normalizedOrbital g r w X y : ℂ) *
        derivative (j+1) (multiplier g r w) (q.1.succ,q.2) (Fin.cons y X)) (pointLaw g) ∧
      (∫ y, (normalizedOrbital g r w X y : ℂ) *
        derivative (j+1) (multiplier g r w) (q.1.succ,q.2) (Fin.cons y X) ∂pointLaw g) = 0) :
    (∑ p : Direction (j+1), ∫ y, ‖v.2 p (Fin.cons y X)‖^2 ∂pointLaw g) ≤
      (∑ q : Direction j, ‖u.2 q X‖^2) + ‖u.1 X‖^2 *
        ∑ p : Direction (j+1), ∫ y,
          ‖derivative (j+1) (multiplier g r w) p (Fin.cons y X)‖^2 ∂pointLaw g := by
  obtain ⟨hφ, hφle⟩ := normalizedOrbital_mass_bound r w hw X
  have hnew (c : Fin 3) :
      (∫ y, ‖v.2 (0,c) (Fin.cons y X)‖^2 ∂pointLaw g) =
        ‖u.1 X‖^2 * ∫ y,
          ‖derivative (j+1) (multiplier g r w) (0,c) (Fin.cons y X)‖^2 ∂pointLaw g := by
    rw [integral_congr_ae (hp.mono fun y hy =>
      congrArg (fun z : ℂ => ‖z‖^2) (hy.1 c))]
    simp only [norm_mul, mul_pow, integral_const_mul]
  have hold (q : Direction j) :
      (∫ y, ‖v.2 (q.1.succ,q.2) (Fin.cons y X)‖^2 ∂pointLaw g) ≤
        ‖u.2 q X‖^2 + ‖u.1 X‖^2 * ∫ y,
          ‖derivative (j+1) (multiplier g r w) (q.1.succ,q.2)
            (Fin.cons y X)‖^2 ∂pointLaw g := by
    rw [integral_congr_ae (hp.mono fun y hy =>
      congrArg (fun z : ℂ => ‖z‖^2) (hy.2 q))]
    rw [(old_coordinate_integral (pointLaw g) (normalizedOrbital g r w X)
      (fun y => derivative (j+1) (multiplier g r w) (q.1.succ,q.2) (Fin.cons y X))
      (u.1 X) (u.2 q X) hφ (hd _) (ho q).1 (ho q).2).2]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) hφle) le_rfl
  rw [sum_directions, sum_directions (fun p => ∫ y,
    ‖derivative (j+1) (multiplier g r w) p (Fin.cons y X)‖^2 ∂pointLaw g)]
  simp_rw [hnew]
  calc
    _ ≤ (∑ c : Fin 3, ‖u.1 X‖^2 * ∫ y,
          ‖derivative (j+1) (multiplier g r w) (0,c) (Fin.cons y X)‖^2 ∂pointLaw g) +
        ∑ q : Direction j, (‖u.2 q X‖^2 + ‖u.1 X‖^2 * ∫ y,
          ‖derivative (j+1) (multiplier g r w) (q.1.succ,q.2)
            (Fin.cons y X)‖^2 ∂pointLaw g) :=
      add_le_add le_rfl (Finset.sum_le_sum fun q _ => hold q)
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

end SFLean.Full.W.DEDUP06
