module

public import SFLean.W.RESID02.KernelComposition
public import SFLean.W.SDX025.KernelL2

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.RESID210

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

theorem composition_sections_integrable {K : X × X → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) {w : X → ℂ} (hw : MemLp w ∞ μ) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      Integrable (fun z => K (x, z) * w z * K (z, y)) μ := by
  filter_upwards [SDX025.kernel_slices_memLp (k := fun x y => K (x, y)) hK] with x hx
  filter_upwards [SDX025.kernel_slices_memLp
    (k := fun x y => K (y, x))
    (hK.comp_measurePreserving Measure.measurePreserving_swap)] with y hy
  have hxw : MemLp (fun z => K (x, z) * w z) 2 μ := hx.mul hw
  exact memLp_one_iff_integrable.mp (hxw.mul hy)

theorem composition_pair_integrable {K : X × X → ℂ}
    (hK : Measurable K) (hK2 : MemLp K 2 (μ.prod μ))
    {w : X → ℂ} (hw : Measurable w) (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C)
    (u v : Lp ℂ 2 μ) :
    Integrable (fun Q : X × X => star (u Q.1) *
      (∫ z, K (Q.1, z) * w z * K (z, Q.2) ∂μ) * v Q.2) (μ.prod μ) := by
  have hi := RESID02.sandwich_triple_integrable hK hK2 hw C hC u v
  apply hi.integral_prod_left.congr
  exact Filter.Eventually.of_forall (fun Q => by
    dsimp only
    rw [← integral_const_mul, ← integral_mul_const]
    congr 1
    funext z
    ring)

end SFLean.Full.W.RESID210
