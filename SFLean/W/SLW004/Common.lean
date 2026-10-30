module

public import SFLean.Full.Slabs.AreaRefinements
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW004
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem norm_sum_sq_le (N : ℕ) (f : Fin N → R3) :
    ‖∑ i, f i‖ ^ 2 ≤ (N : ℝ) * ∑ i, ‖f i‖ ^ 2 := by
  calc
    _ ≤ (∑ i, ‖f i‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2
        (norm_sum_le _ _)
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin N => (1 : ℝ)) (fun i => ‖f i‖)

theorem sum_lintegral_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (N : ℕ) (f : Fin N → α → R3)
    (hf : ∀ i, Measurable (f i)) (B : ℝ≥0∞)
    (hB : ∀ i, (∫⁻ x, ENNReal.ofReal (‖f i x‖ ^ 2) ∂μ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (‖∑ i, f i x‖ ^ 2) ∂μ) ≤ (N : ℝ≥0∞) ^ 2 * B := by
  calc
    _ ≤ ∫⁻ x, (N : ℝ≥0∞) * ∑ i, ENNReal.ofReal (‖f i x‖ ^ 2) ∂μ := by
      apply lintegral_mono
      intro x
      calc
        _ ≤ ENNReal.ofReal ((N : ℝ) * ∑ i, ‖f i x‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal (norm_sum_sq_le N (fun i => f i x))
        _ = _ := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
          simp
    _ = (N : ℝ≥0∞) * ∑ i, ∫⁻ x, ENNReal.ofReal (‖f i x‖ ^ 2) ∂μ := by
      rw [lintegral_const_mul]
      rw [lintegral_finsetSum _ (fun i _ => ((hf i).norm.pow_const 2).ennreal_ofReal)]
      exact Finset.measurable_sum _ fun i _ => ((hf i).norm.pow_const 2).ennreal_ofReal
    _ ≤ (N : ℝ≥0∞) * ∑ _i : Fin N, B :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hB i)
    _ = _ := by simp [pow_two, mul_assoc]

theorem rawSlab_lintegral_le
    {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (s : Duration) (Y Z : Config N X)
    (F : Slab N X → ℝ≥0∞) (hF : Measurable F) (B : ℝ≥0∞)
    (hB : ∀ π : Equiv.Perm (Fin N),
      (∫⁻ x, F (⟨π, π.bijective⟩, x) ∂G.bridge s Y (fun i => Z (π i))) ≤ B) :
    (∫⁻ d, F d ∂rawSlab G s (Y,Z)) ≤
      (N.factorial : ℝ≥0∞)⁻¹ * (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) * B := by
  unfold rawSlab
  rw [lintegral_smul_measure, lintegral_sum_measure, tsum_fintype]
  calc
    _ ≤ (N.factorial : ℝ≥0∞)⁻¹ * ∑ _π : Equiv.Perm (Fin N), B := by
      apply mul_le_mul' le_rfl
      apply Finset.sum_le_sum
      intro π _
      rw [lintegral_map hF measurable_prodMk_left]
      exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hB π)
    _ = _ := by simp [mul_assoc]

theorem finite_bound_to_nnreal (B : ℝ≥0∞) (hB : B ≠ ⊤) :
    ∃ C : NNReal, B ≤ C := by
  exact ⟨B.toNNReal, (ENNReal.coe_toNNReal hB).ge⟩

theorem lattice_product_tsum {A : Type*} (n : ℕ) (f : Fin n → A → ℝ≥0∞) :
    (∑' k : Fin n → A, ∏ i, f i (k i)) = ∏ i, ∑' k, f i k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => A)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ih, ENNReal.tsum_mul_right]

end SFLean.Full.W.SLW004
