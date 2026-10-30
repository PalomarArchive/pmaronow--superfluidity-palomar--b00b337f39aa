module

public import SFLean.Full.Contrib.CMM.OperatorLeaves
public import SFLean.W.AMM19.Field

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace SFLean.Full.W.CMM19
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.CMM

theorem normalization_lipschitz (a : Application) (ha : a.Valid) :
    ∃ K : ℝ≥0, LipschitzWith K (colorNormalization a.constants a.q
      a.event a.lam a.sites a.nstar) := by
  let w := eta a.constants a.q a.event a.lam
  let S (x : R3) := 1+∑ n ∈ Finset.range (a.nstar+1),
    w n*cutoff a.q.geometry a.sites n x^2
  let R : ℝ≥0 := ∑ n ∈ Finset.range (a.nstar+1), ‖w n‖₊*2
  have hA : a.sites.Nonempty := ha.2.2.2.2.2.1
  have hw (n : ℕ) : 0 ≤ w n := by
    exact mul_nonneg (SFLean.Full.W.F2SAN005.ell_nonneg a ha n)
      (Real.exp_pos _).le
  have hS (x : R3) : 1 ≤ S x := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ =>
      mul_nonneg (hw n) (sq_nonneg _))
  have hLip : LipschitzWith R S := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |S x-S y| ≤ (R : ℝ)*dist x y
    simp only [S, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, R, NNReal.coe_sum,
      NNReal.coe_mul, coe_nnnorm, NNReal.coe_ofNat]
    calc
      _ ≤ ∑ n ∈ Finset.range (a.nstar+1), |w n*cutoff a.q.geometry a.sites n x^2-
          w n*cutoff a.q.geometry a.sites n y^2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range (a.nstar+1), ‖w n‖*2*dist x y := by
        apply Finset.sum_le_sum
        intro n _
        rw [← mul_sub, abs_mul, ← Real.norm_eq_abs, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (SFLean.Full.W.AMM19.cutoff_square_lipschitz
          a.q.geometry a.sites hA n).dist_le_mul x y
      _ = _ := (Finset.sum_mul _ _ _).symm
  refine ⟨‖(1/2 : ℝ)‖₊*R, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist ((1/2 : ℝ)*Real.log (S x)) ((1/2 : ℝ)*Real.log (S y)) ≤ _
  rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.norm_eq_abs,
    NNReal.coe_mul, coe_nnnorm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (SFLean.Full.W.AMM19.log_lipschitz_on.dist_le_mul
    (S x) (hS x) (S y) (hS y)).trans (by
      simpa only [NNReal.coe_one, one_mul] using hLip.dist_le_mul x y)

theorem gradientValue_nonneg (a : Application) (X : Start a.q.N) :
    0 ≤ gradientValue a X :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sq_nonneg _)

theorem gradientValue_measurable (a : Application) : Measurable (gradientValue a) := by
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul (((measurable_fderiv ℝ _).norm.comp
    (measurable_pi_apply i)).pow_const 2)

theorem gradientValue_bounded (a : Application) (ha : a.Valid) :
    ∃ R : ℝ, ∀ X, |gradientValue a X| ≤ R := by
  obtain ⟨K, hK⟩ := normalization_lipschitz a ha
  refine ⟨∑ _ : Fin a.q.N, 3*(K:ℝ)^2, fun X => ?_⟩
  rw [abs_of_nonneg (gradientValue_nonneg a X)]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hK) 2

theorem gradientValue_reindex (a : Application) (π : Equiv.Perm (Fin a.q.N))
    (X : Start a.q.N) : gradientValue a (fun i => X (π i)) = gradientValue a X := by
  unfold gradientValue
  exact Equiv.sum_comp π (fun i => 3*‖fderiv ℝ (colorNormalization a.constants
    a.q a.event a.lam a.sites a.nstar) (X i)‖^2)

end SFLean.Full.W.CMM19
