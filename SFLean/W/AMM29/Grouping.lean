module

public import SFLean.W.AMM29.Blocks

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators ENNReal
namespace SFLean.Full.W.AMM29
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Sandwich

def occupationDenominator (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1)) : ℕ :=
  (a.q.N-occupationTotal a o).factorial * ∏ n, (o n).val.factorial

theorem occupation_class_factorial (a : Application)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (ho : occupationTotal a o ≤ a.q.N) :
    Fintype.card {σ : Assignment a.q.N (a.nstar+1) // occupationVector σ = o} *
      occupationDenominator a o = a.q.N.factorial := by
  have h := occupation_class_card (occupationAssignment a o)
  simpa only [occupationVector_assignment a o ho, occupationDenominator, occupationTotal,
    Fintype.card_eq_nat_card] using h

theorem inverse_count (b c d : ℕ) (hb : b ≠ 0) (hd : d ≠ 0) (h : c*d = b) :
    (b : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞) = (d : ℝ≥0∞)⁻¹ := by
  have hb₀ : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  have hd₀ : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
  have he : (c : ℝ≥0∞)*(d : ℝ≥0∞) = (b : ℝ≥0∞) := by exact_mod_cast h
  apply (ENNReal.mul_left_inj hd₀ (by simp)).mp
  calc
    _ = (b : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞)*(d : ℝ≥0∞)) := mul_assoc _ _ _
    _ = 1 := by rw [he, ENNReal.inv_mul_cancel hb₀ (by simp)]
    _ = _ := (ENNReal.inv_mul_cancel hd₀ (by simp)).symm

theorem occupation_normalization (a : Application)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (ho : occupationTotal a o ≤ a.q.N) :
    (a.q.N.factorial : ℝ≥0∞)⁻¹ *
      (Fintype.card {σ : Assignment a.q.N (a.nstar+1) // occupationVector σ = o} : ℝ≥0∞) =
        (occupationDenominator a o : ℝ≥0∞)⁻¹ := by
  apply inverse_count _ _ _ (Nat.factorial_ne_zero _) _ (occupation_class_factorial a o ho)
  exact Nat.mul_ne_zero (Nat.factorial_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr (fun n _ => Nat.factorial_ne_zero _))

theorem sum_assignments (a : Application) (F : Assignment a.q.N (a.nstar+1) → ℝ≥0∞)
    (hF : ∀ (σ : Assignment a.q.N (a.nstar+1)) (p : Equiv.Perm (Fin a.q.N)),
      F (fun i => σ (p i)) = F σ) :
    (a.q.N.factorial : ℝ≥0∞)⁻¹ * ∑ σ, F σ =
      ∑ o : Fin (a.nstar+1) → Fin (a.q.N+1),
        if occupationTotal a o ≤ a.q.N then
          (occupationDenominator a o : ℝ≥0∞)⁻¹ * F (occupationAssignment a o) else 0 := by
  calc
    _ = (a.q.N.factorial : ℝ≥0∞)⁻¹ *
        ∑ o : Fin (a.nstar+1) → Fin (a.q.N+1),
          ∑ σ : {σ : Assignment a.q.N (a.nstar+1) // occupationVector σ = o}, F σ.val :=
      congrArg (fun x => (a.q.N.factorial : ℝ≥0∞)⁻¹*x)
        (Fintype.sum_fiberwise occupationVector F).symm
    _ = ∑ o : Fin (a.nstar+1) → Fin (a.q.N+1),
        (a.q.N.factorial : ℝ≥0∞)⁻¹ *
          ∑ σ : {σ : Assignment a.q.N (a.nstar+1) // occupationVector σ = o}, F σ.val :=
      Finset.mul_sum _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro o _
      by_cases ho : occupationTotal a o ≤ a.q.N
      · rw [ite_eq_left ho]
        have he (σ : {σ : Assignment a.q.N (a.nstar+1) // occupationVector σ = o}) :
            F σ.val = F (occupationAssignment a o) := by
          have hc : ∀ c, colorCount σ.val c = colorCount (occupationAssignment a o) c :=
            (counts_eq_iff _ _).mpr (σ.property.trans (occupationVector_assignment a o ho).symm)
          obtain ⟨p, hp⟩ := exists_relabel σ.val (occupationAssignment a o) hc
          rw [← funext hp]
          exact hF _ p
        simp_rw [he]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          occupation_normalization a o ho]
      · rw [ite_eq_right ho]
        have hempty : IsEmpty {σ : Assignment a.q.N (a.nstar+1) // occupationVector σ = o} :=
          ⟨fun σ => ho (by
            have ht := occupationVector_total σ.val
            rw [σ.property] at ht
            exact ht)⟩
        let := hempty
        simp

end SFLean.Full.W.AMM29
