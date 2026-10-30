module

public import SFLean.Full.Contrib.UFK.EuclideanZeroLeaves
public import SFLean.W.UFK05S.Endpoint

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK05S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK

theorem EuclideanZeroGrowthStatement_holds :
    SFLean.Full.Contrib.UFK.EuclideanZeroGrowthStatement := by
  intro ι _ _ G hG _hb P hP hzero t ht g
  by_cases htz : t = 0
  · subst t
    simp [hzero 0 le_rfl, one_apply_eq_self]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm htz)
    let τ : Defs.Paths.Duration := ⟨t, htpos⟩
    have hrepr := hP t htpos g (P t g)
    have hbound := gaussian_kernelPair_quadratic τ
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0) τ)
      (fun x y => HFKA03.zeroKernel_norm_le hG τ x y)
      (g : EuclideanL2 ι) (P t g : EuclideanL2 ι) hrepr.1
    have hsq : ‖P t g‖^2 ≤ (‖g‖^2 + ‖P t g‖^2) / 2 := by
      calc
        ‖P t g‖^2 = ‖inner ℂ (P t g) (P t g)‖ := by
          simp [inner_self_eq_norm_sq_to_K]
        _ = ‖∫ z, kernelPair (euclideanLaw ι)
            (euclideanKernel ι (fun _ => 1) G (fun _ => 0) τ) g (P t g) z
            ∂((euclideanLaw ι).prod (euclideanLaw ι))‖ := by rw [← hrepr.2]
        _ ≤ _ := hbound
    have hcontract : ‖P t g‖ ≤ ‖g‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [hsq])
    simpa only [zero_mul, Real.exp_zero, one_mul] using hcontract

end SFLean.Full.W.UFK05S
