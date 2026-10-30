module

public import SFLean.Full.Winding.KernelNodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.PATH027

/-- The division-free arithmetic--geometric mean inequality, including infinite inputs. -/
theorem ennreal_two_mul_le_add_sq (a b : ℝ≥0∞) :
    2 * a * b ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  lift a to NNReal using ha with a
  lift b to NNReal using hb with b
  exact_mod_cast (two_mul_le_add_sq a b)

/-- A measure-preserving change of variables cannot increase this overlap. -/
theorem invariant_overlap_le_square {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {T : α → α} (hT : MeasurePreserving T μ μ)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y * f (T y) ∂μ) ≤ ∫⁻ y, f y ^ 2 ∂μ := by
  apply (ENNReal.mul_le_mul_iff_right (a := 2) two_ne_zero ENNReal.ofNat_ne_top).mp
  calc
    2 * (∫⁻ y, f y * f (T y) ∂μ) = ∫⁻ y, 2 * f y * f (T y) ∂μ := by
      simpa only [Pi.mul_apply, Function.comp_apply, mul_assoc] using
        (lintegral_const_mul (μ := μ) 2 (hf.mul (hf.comp hT.measurable))).symm
    _ ≤ ∫⁻ y, f y ^ 2 + f (T y) ^ 2 ∂μ :=
      lintegral_mono fun y => ennreal_two_mul_le_add_sq (f y) (f (T y))
    _ = (∫⁻ y, f y ^ 2 ∂μ) + ∫⁻ y, f y ^ 2 ∂μ := by
      rw [lintegral_add_left (hf.pow_const 2)]
      rw [hT.lintegral_comp (hf.pow_const 2)]
    _ = 2 * (∫⁻ y, f y ^ 2 ∂μ) := (two_mul _).symm

open SFLean.Full.Defs.Paths SFLean.Full.Winding

/-- The translated half-kernel overlap is bounded by the partition function. -/
theorem OverlapCauchyStatement_holds : SFLean.Full.Winding.OverlapCauchyStatement := by
  intro htrans hjoint hrep hdom hborel N L a β _hstd _hfinite hfactor v
  have hk : Measurable (fun p : Configuration N L × Configuration N L =>
      halfKernel N L a β p.1 p.2) :=
    hborel hjoint hrep hdom N L a (halfDuration β)
  have hsection (X : Configuration N L) :
      Measurable (fun Y : Configuration N L => halfKernel N L a β X Y) :=
    hk.comp (f := fun Y : Configuration N L => (X, Y))
      (measurable_const.prodMk measurable_id)
  calc
    overlap N L a β v =
        ∫⁻ X in allowed N L a, ∫⁻ Y in allowed N L a,
          halfKernel N L a β X Y * halfKernel N L a β X (translate N L v Y)
          ∂torusLebesgue N L ∂torusLebesgue N L := hfactor.1 v
    _ ≤ ∫⁻ X in allowed N L a, ∫⁻ Y in allowed N L a,
          halfKernel N L a β X Y ^ 2 ∂torusLebesgue N L ∂torusLebesgue N L := by
      apply lintegral_mono
      intro X
      exact invariant_overlap_le_square _ (htrans N L a v) (hsection X)
    _ = partition N L a β := hfactor.2

end SFLean.Full.W.PATH027
