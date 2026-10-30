module

public import SFLean.W.WRX020.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.WRX020

open SFLean.Full.Operators SFLean.Full.Response

theorem norm_sum_sq_le {H : Type*} [NormedAddCommGroup H] {n : ℕ} (v : Fin n → H) :
    ‖∑ j, v j‖ ^ 2 ≤ (n : ℝ) * ∑ j, ‖v j‖ ^ 2 := by
  calc
    ‖∑ j, v j‖ ^ 2 ≤ (∑ j, ‖v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (n : ℝ) * ∑ j, ‖v j‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n => (1 : ℝ)) (fun j => ‖v j‖)

theorem total_gradient_bound {N : ℕ} {L : Length} (u : TorusJet N L) :
    (∑ b : Fin 3, ‖∑ j : Fin N, gradient u (j, b)‖ ^ 2) ≤ (N : ℝ) * kinetic u := by
  calc
    _ ≤ ∑ b : Fin 3, (N : ℝ) * ∑ j : Fin N, ‖gradient u (j, b)‖ ^ 2 :=
      Finset.sum_le_sum (fun b _ => norm_sum_sq_le (fun j => gradient u (j, b)))
    _ = (N : ℝ) * kinetic u := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [kinetic, Fintype.sum_prod_type]

theorem MomentumEnergyStatement_holds : SFLean.Full.Response.MomentumEnergyStatement := by
  intro N L a B hB hD k c
  calc
    _ = ∑ b : Fin 3, ‖∑ j : Fin N, gradient (blockJet B k c) (j, b)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [hD k b c, norm_smul]
      simp
    _ ≤ (N : ℝ) * kinetic (blockJet B k c) := total_gradient_bound _
    _ = (N : ℝ) * B.energy k * ‖blockScalar B k c‖ ^ 2 := by
      rw [block_kinetic B hB k c, mul_assoc]

end SFLean.Full.W.WRX020
