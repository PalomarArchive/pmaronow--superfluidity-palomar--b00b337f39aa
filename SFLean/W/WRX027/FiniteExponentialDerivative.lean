module

public import SFLean.W.WRX027.DiagonalTrace
public import SFLean.W.WRX027.ScalarBounds

@[expose] public section

noncomputable section

namespace SFLean.Full.W.WRX027

open SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Response
open scoped BigOperators

theorem FiniteExponentialDerivativeStatement_holds :
    SFLean.Full.Response.FiniteExponentialDerivativeStatement := by
  intro hdiag N L a B hB hH hE β
  unfold BlockDerivativeBound
  rw [← forall_and]
  intro k
  obtain ⟨Q, p, hQ, hQQ, hd⟩ := hdiag (B.size k) (B.momentum k) (hH.1 k) (hH.2 k)
  let ℓ : Fin (B.size k) → R3 →L[ℝ] ℝ :=
    fun i => (-2 * β.val / L.val) • innerSL ℝ (jointVector p i)
  have hp (i : Fin (B.size k)) : ‖jointVector p i‖ ≤ Real.sqrt (N * B.energy k) :=
    jointVector_energy_bound B hB hE k Q p hQ hQQ hd i
  have hf : (fun x => blockTraceTerm B β x k) =
      (fun x => (Real.exp (-β.val * B.energy k) : ℂ) *
        ∑ i, (Real.exp (ℓ i x) : ℂ)) := by
    funext x
    rw [blockTraceTerm, blockMomentum,
      trace_exp_joint (B.size k) (B.momentum k) Q p hQ hQQ hd (-2 * β.val / L.val) x]
    rfl
  constructor
  · rw [hf]
    exact contDiff_const.mul (ContDiff.sum (fun i _ => exp_linear_contDiff (ℓ i) 2))
  · intro j _ r hr x hx
    rw [hf]
    apply norm_exp_sum_derivative
    · intro i
      exact momentum_functional_norm N L β (B.energy k) (jointVector p i) (hp i)
    · intro i
      exact momentum_functional_le N L β (B.energy k) r (hB.2.1 k).1
        (jointVector p i) (hp i) x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

end SFLean.Full.W.WRX027
