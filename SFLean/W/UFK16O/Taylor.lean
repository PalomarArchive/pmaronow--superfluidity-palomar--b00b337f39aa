module

public import SFLean.W.UFK16O.Moment
public import SFLean.W.UFK16S.TaylorPointwise

@[expose] public section

/-! Proof of the integrated quadratic Taylor bound of UFK16S. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK16O

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

theorem EuclideanBridgeTaylorPairBoundStatement_holds :
    Contrib.UFK16S.EuclideanBridgeTaylorPairBoundStatement := by
  intro ι _ _ κ hκ G hG V hV M hM hb f g t ht hsmall
  let τ : Duration := ⟨t, ht⟩
  have hRm : Measurable (fun z : Euclidean ι × Euclidean ι =>
      Contrib.UFK16S.taylorRemainderKernel ι κ G V τ z.1 z.2) :=
    ((UFK12S.euclideanKernel_measurable κ hG V hV M hb τ).sub (zk_measurable κ hG τ)).sub
      (firstMomentKernel_measurable κ hG V hV τ)
  have hRb : ∀ x y, ‖Contrib.UFK16S.taylorRemainderKernel ι κ G V τ x y‖ ≤
      (M * t) ^ 2 * gaussianDensity ι κ τ x y := by
    intro x y
    calc
      _ ≤ (M * τ.val) ^ 2 * ‖euclideanKernel ι κ G (fun _ => 0) τ x y‖ :=
        UFK16S.taylorRemainderKernel_norm_le κ hκ G hG V hV M hM hb τ hsmall x y
      _ ≤ (M * t) ^ 2 * gaussianDensity ι κ τ x y :=
        mul_le_mul_of_nonneg_left (zk_norm_le κ hκ hG τ x y) (sq_nonneg _)
  obtain ⟨hI, hle⟩ := kernelPair_of_le κ hκ τ (Contrib.UFK16S.taylorRemainderKernel ι κ G V τ)
    hRm ((M * t) ^ 2) (sq_nonneg _) hRb (g : EuclideanL2 ι) (f : EuclideanL2 ι)
  refine ⟨hI, ?_⟩
  calc
    _ ≤ (M * t) ^ 2 * (‖(g : EuclideanL2 ι)‖ * ‖(f : EuclideanL2 ι)‖) := hle
    _ = (M * t) ^ 2 * ‖f‖ * ‖g‖ := by
      rw [Submodule.coe_norm, Submodule.coe_norm]
      ring

end SFLean.Full.W.UFK16O
