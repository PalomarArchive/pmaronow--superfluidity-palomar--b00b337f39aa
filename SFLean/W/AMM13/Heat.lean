module

public import SFLean.Full.Contrib.AMM13.Halves
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.F2SAN009.Gaussian

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem uniform_cube_heat (L : Length) (hL : 1 ≤ L.val) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1) (u : R3) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (k : Fin 3 → ℤ) :
    heatDensity (duration t) (L.val • (u+integerVector k)) ≤
      ((4*Real.pi)^(-3/2 : ℝ)*Real.exp (3/2))*t^(-3/2 : ℝ)*
        ∏ i, Real.exp (-(1/4:ℝ)*|(k i:ℝ)|) := by
  have hLsq : 1 ≤ L.val^2 := by nlinarith
  have hc : (1/4:ℝ) ≤ L.val^2/(4*t) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*t)).mpr
    nlinarith
  have hs : (∑ i, (|(k i:ℝ)|-2)/4) ≤
      ∑ i, (L.val^2/(4*t))*(u i+(k i:ℝ))^2 := by
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ (u i+(k i:ℝ))^2/4 :=
        div_le_div_of_nonneg_right (PATH009.shifted_square_lower _ _ (hu i).1 (hu i).2) (by norm_num)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (u i+(k i:ℝ)))]
  have hn : ‖L.val • (u+integerVector k)‖^2 = L.val^2*∑ i, (u i+(k i:ℝ))^2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq]
    rfl
  have he : -‖L.val • (u+integerVector k)‖^2/(4*t) ≤
      3/2 + ∑ i, -(1/4:ℝ)*|(k i:ℝ)| := by
    rw [hn]
    calc
      _ = -(∑ i, (L.val^2/(4*t))*(u i+(k i:ℝ))^2) := by rw [← Finset.mul_sum]; ring
      _ ≤ -(∑ i, (|(k i:ℝ)|-2)/4) := neg_le_neg hs
      _ = _ := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const]
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring
  unfold heatDensity
  have hdt : (duration t).val = t := by simp [duration, ht]
  rw [hdt, Real.rpow_eq_pow, Real.mul_rpow (by positivity) ht.le]
  calc
    _ ≤ (4*Real.pi)^(-3/2 : ℝ)*t^(-3/2 : ℝ)*
        Real.exp (3/2+∑ i, -(1/4:ℝ)*|(k i:ℝ)|) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = _ := by rw [Real.exp_add, Real.exp_sum]; ring

theorem uniform_lift_heat : ∃ H : ℝ, 0 < H ∧
    (4*Real.pi)^(-3/2 : ℝ) ≤ H ∧ ∀ L : Length, 1 ≤ L.val → ∀ t : ℝ,
      0 < t → t ≤ 1 → ∀ x : R3,
      (∑' k : Fin 3 → ℤ, ENNReal.ofReal
        (heatDensity (duration t) (x+L.val • integerVector k))) ≤
          ENNReal.ofReal (H*t^(-3/2 : ℝ)) := by
  let A : ℝ := (4*Real.pi)^(-3/2 : ℝ)*Real.exp (3/2)
  let f : ℤ → ℝ := fun k => Real.exp (-(1/4:ℝ)*|(k:ℝ)|)
  let S : ℝ := ∑' k, f k
  have hf : Summable f := PATH009.integer_exp_summable (1/4) (by norm_num)
  have hf0 : ∀ k, 0 ≤ f k := fun k => (Real.exp_pos _).le
  have hS : 0 ≤ S := tsum_nonneg hf0
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨(4*Real.pi)^(-3/2 : ℝ)+A*S^3+1, by positivity, ?_, ?_⟩
  · have hp : 0 ≤ A*S^3 := by positivity
    linarith
  intro L hL t ht ht1 x
  obtain ⟨n, u, hu, hshift⟩ := PATH009.fundamental_cube_reduction L x
  calc
    _ = ∑' k : Fin 3 → ℤ, ENNReal.ofReal
        (heatDensity (duration t) (x+L.val • integerVector (k-n))) :=
      ((Equiv.subRight n).tsum_eq _).symm
    _ = ∑' k : Fin 3 → ℤ, ENNReal.ofReal
        (heatDensity (duration t) (L.val • (u+integerVector k))) := by simp_rw [hshift]
    _ ≤ ∑' k : Fin 3 → ℤ, ENNReal.ofReal (A*t^(-3/2 : ℝ))*
        ∏ i, ENNReal.ofReal (f (k i)) := by
      apply ENNReal.tsum_le_tsum
      intro k
      calc
        _ ≤ ENNReal.ofReal ((A*t^(-3/2 : ℝ))*∏ i, f (k i)) :=
          ENNReal.ofReal_le_ofReal (uniform_cube_heat L hL t ht ht1 u hu k)
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_prod_of_nonneg (fun i _ => hf0 (k i))]
    _ = ENNReal.ofReal ((A*t^(-3/2 : ℝ))*S^3) := by
      rw [ENNReal.tsum_mul_left, PATH009.lattice_product_sum 3 (fun k => ENNReal.ofReal (f k)),
        ← ENNReal.ofReal_tsum_of_nonneg hf0 hf, ← ENNReal.ofReal_pow hS,
        ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hb : 0 ≤ (4*Real.pi)^(-3/2 : ℝ) := by positivity
      have hp : 0 ≤ t^(-3/2 : ℝ) := by positivity
      nlinarith

end SFLean.Full.W.AMM13
