module

public import SFLean.Full.Contrib.RESID202.Modes
public import SFLean.W.LTX007.Transport

@[expose] public section

noncomputable section
open Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID202
open SFLean.Full.Thermal.Energy

theorem minmaxOn_positive_scale {g : Geometry} {j : ℕ}
    (D : Set (Jet g j)) (q : Jet g j → ℝ) (a : ℝ) (ha : 0 < a) (k : ℕ) :
    minmaxOn D (fun u => a * q u) k = (a : EReal) * minmaxOn D q k := by
  have h := LTX007.minmax_linear_transport
    (LinearMap.id : Jet g j →ₗ[ℂ] Jet g j) Function.injective_id
    Prod.fst Prod.fst D D q (fun u => a * q u) (LTX007.positiveMulIso a ha)
    (fun _ hu => hu) (fun v hv => ⟨v, hv, rfl⟩) (fun _ => rfl)
    (fun u _ => by rw [LTX007.positiveMulIso_apply]; rfl) k
  simpa only [minmaxOn, levelSup, SFLean.Full.Operators.minmax,
    SFLean.Full.Operators.levelSup, LTX007.positiveMulIso_apply] using h

theorem heatWeight_scaled_level (a : ℝ) (t : ℝ) (e : ℝ) :
    heatWeight t⁻¹ ((a : EReal) * (e : EReal)) =
      heatWeight (a * t)⁻¹ (e : EReal) := by
  rw [← EReal.coe_mul]
  simp only [heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte,
    EReal.toReal_coe, div_inv_eq_mul]
  congr 2
  ring

end SFLean.Full.W.RESID202
