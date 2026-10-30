module

public import SFLean.Full.Contrib.UFK.PeriodicZeroLeaves
public import SFLean.W.UFK10S.KernelEstimate

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK10S

open Operators Contrib.BHYP Contrib.UFK

theorem PeriodicZeroGrowthStatement_holds :
    SFLean.Full.Contrib.UFK.PeriodicZeroGrowthStatement := by
  intro ι _ _ L κ hκ G hG P hpair hzero t ht f
  by_cases ht0 : t = 0
  · subst t
    rw [hzero 0 le_rfl]
    simp
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hy := periodicPair_young ι L κ hκ G hG ⟨t, htpos⟩
      (f : PeriodicL2 ι L) (P t f : PeriodicL2 ι L)
    have hs : ‖P t f‖^2 ≤ (‖P t f‖^2 + ‖f‖^2) / 2 := by
      calc
        ‖P t f‖^2 = ‖inner ℂ (P t f) (P t f)‖ := by
          rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
        _ = ‖∫ z, kernelPair (periodicLaw ι L)
            (periodicKernel ι L κ G (fun _ => 0) ⟨t, htpos⟩)
            (f : PeriodicL2 ι L) (P t f : PeriodicL2 ι L) z
              ∂((periodicLaw ι L).prod (periodicLaw ι L))‖ := by
          rw [(hpair t htpos f (P t f)).2]
        _ ≤ _ := hy
    have hc : ‖P t f‖ ≤ ‖f‖ := by
      nlinarith [norm_nonneg (P t f), norm_nonneg f]
    simpa only [zero_mul, Real.exp_zero, one_mul] using hc

end SFLean.Full.W.UFK10S
