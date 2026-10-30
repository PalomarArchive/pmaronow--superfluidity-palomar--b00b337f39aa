module

public import SFLean.W.LTX007.Pullback
public import SFLean.W.LTX007.Transport

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.LTX007

open SFLean.Full.Operators SFLean.Full.Torus

/-- Transport the actual trial spaces and their extended-real variational levels. -/
theorem MinmaxDilationStatement_holds : SFLean.Full.Torus.MinmaxDilationStatement := by
  intro hL2 hsmooth hclosure hform N L s a _hN ha _hne θ k
  have hd := jetDilation_domains hL2 hsmooth hclosure N L s a ha
  have hc : 0 < s.val⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr s.property)
  rw [← positiveMulIso_apply _ hc]
  refine minmax_linear_transport (jetDilation hL2 N L s)
    (jetDilation_injective hL2 N L s) scalar scalar
    (torusFormDomain N (scaledSide L s) (a / s.val)) (torusFormDomain N L a)
    (twisted θ) (twisted θ) (positiveMulIso (s.val⁻¹ ^ 2) hc)
    hd.1 hd.2 (jetDilation_scalar_norm hL2 N L s) ?_ k
  intro u hu
  rw [positiveMulIso_apply, ← EReal.coe_mul]
  exact congrArg (fun r : ℝ => (r : EReal))
    (hform hL2 N L s a ha u hu (jetDilation hL2 N L s u) (hd.1 u hu)
      (jetDilation_scaling hL2 N L s u) θ).symm

end SFLean.Full.W.LTX007
