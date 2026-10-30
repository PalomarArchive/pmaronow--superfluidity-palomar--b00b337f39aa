module

public import SFLean.Full.Contrib.UFK13S.Comparison
public import SFLean.W.UFK13S.KernelComparison
public import SFLean.W.UFK13S.PairingBound

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK13S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05
open SFLean.Full.W.HFKA02

theorem EuclideanFieldOperatorComparisonStatementV3_holds :
    SFLean.Full.Contrib.UFK13S.EuclideanFieldOperatorComparisonStatementV3 := by
  intro ι _ _ κ hκ G hG V hV M hM hbound P₀ P hpair₀ hpair hid₀ hnorm₀ hnegative t ht
  by_cases htp : 0 < t
  · have hq : 0 ≤ Real.exp (M * t) - 1 := by
      have h := Real.exp_le_exp.mpr (mul_nonneg hM ht)
      simpa only [Real.exp_zero, sub_nonneg] using h
    apply operator_domination G hG (P t - P₀ t) (P₀ t)
      (fun x y => euclideanKernel ι κ G V ⟨t, htp⟩ x y -
        euclideanKernel ι κ G (fun _ => 0) ⟨t, htp⟩ x y)
      (euclideanKernel ι κ G (fun _ => 0) ⟨t, htp⟩)
      (fun _ _ => rfl) (Real.exp (M * t) - 1) hq
      (euclideanKernel_difference_le κ hκ G hG V hV M hbound ⟨t, htp⟩)
    · intro f g
      rw [sub_apply, inner_sub_right,
        (hpair t htp f g).2, (hpair₀ t htp f g).2,
        ← integral_sub (hpair t htp f g).1 (hpair₀ t htp f g).1]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simp only [kernelPair]; ring
    · exact hpair₀ t htp
    · exact hnorm₀ t ht
  · have hteq : t = 0 := le_antisymm (le_of_not_gt htp) ht
    subst t
    rw [hnegative 0 le_rfl, hid₀, sub_self, ContinuousLinearMap.opNorm_zero]
    simp

end SFLean.Full.W.UFK13S
