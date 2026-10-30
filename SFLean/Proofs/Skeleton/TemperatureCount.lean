module

public import SFLean.Statements.Skeleton.Nodes

@[expose] public section

noncomputable section
open MeasureTheory Filter Real
namespace SFLean.Skeleton

/-- `T n_β ≥ 1/(2δ)` for `β = 1/T > δ > 0`, with `n_β = ⌊β/δ⌋` (end of the proof of Prop. 10.1). -/
theorem T_nbeta {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hβ : δ < 1 / T) :
    1 / (2 * δ) ≤ T * ⌊(1 / T) / δ⌋₊ := by
  set x := (1 / T) / δ
  have hx : 1 ≤ x := by rw [le_div_iff₀ hδ]; linarith
  have h1 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have h3 : x / 2 ≤ ⌊x⌋₊ := by linarith
  have : T * (x / 2) = 1 / (2 * δ) := by simp only [x]; field_simp
  nlinarith


/-- The full slab count node. -/
theorem node_temperature_count : NodeTemperatureCountStatement := @T_nbeta

end SFLean.Skeleton
