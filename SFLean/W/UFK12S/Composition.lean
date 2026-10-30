module

public import SFLean.W.UFK12S.Convolution
public import SFLean.W.UFK12S.Action
public import SFLean.W.UFK12S.Fubini

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK12S
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK12S SFLean.Full.Defs.Paths

theorem EuclideanFieldCompositionStatement_of_kernel_nodes
    (hbridge : EuclideanBridgeDisintegrationStatement)
    (hact : EuclideanFieldActionCarrierStatement)
    (hfubini : EuclideanFieldFubiniStatement) :
    SFLean.Full.Contrib.UFK.EuclideanFieldCompositionStatement := by
  intro ι _ _ κ hκ G hG hzero V hV M hM hbound P hpair hnegative s t hs ht
  rcases eq_or_lt_of_le hs with rfl | hs
  · rw [zero_add, hnegative 0 le_rfl]
    rfl
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [add_zero, hnegative 0 le_rfl]
    rfl
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hae := euclideanAction_ae hact κ hκ G hG hzero V hV M hM hbound P hpair
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hae ⟨s+t, add_pos hs ht⟩ f,
    hae ⟨s, hs⟩ (P t f)] with x hsum hcomp
  change (P (s+t) f : EuclideanL2 ι) x = (P s (P t f) : EuclideanL2 ι) x
  rw [hsum, hcomp]
  symm
  have hK (z : Euclidean ι) :=
    (euclideanKernel_convolution hbridge κ hκ hG V hV M hbound
      ⟨s, hs⟩ ⟨t, ht⟩ x z).2
  calc
    _ = ∫ y, euclideanKernel ι κ G V ⟨s, hs⟩ x y *
        (∫ z, euclideanKernel ι κ G V ⟨t, ht⟩ y z * (f : EuclideanL2 ι) z
          ∂euclideanLaw ι) ∂euclideanLaw ι := by
      apply integral_congr_ae
      filter_upwards [hae ⟨t, ht⟩ f] with y hy
      rw [hy]
    _ = ∫ y, ∫ z, euclideanKernel ι κ G V ⟨s, hs⟩ x y *
        (euclideanKernel ι κ G V ⟨t, ht⟩ y z * (f : EuclideanL2 ι) z)
          ∂euclideanLaw ι ∂euclideanLaw ι := by simp_rw [integral_const_mul]
    _ = ∫ z, ∫ y, euclideanKernel ι κ G V ⟨s, hs⟩ x y *
        (euclideanKernel ι κ G V ⟨t, ht⟩ y z * (f : EuclideanL2 ι) z)
          ∂euclideanLaw ι ∂euclideanLaw ι :=
      integral_integral_swap (hfubini ι κ hκ G hG hzero V hV M hM hbound
        ⟨s, hs⟩ ⟨t, ht⟩ f x)
    _ = ∫ z, (∫ y, euclideanKernel ι κ G V ⟨s, hs⟩ x y *
        euclideanKernel ι κ G V ⟨t, ht⟩ y z ∂euclideanLaw ι) *
          (f : EuclideanL2 ι) z ∂euclideanLaw ι := by
      simp_rw [← mul_assoc, integral_mul_const]
    _ = _ := by simp_rw [hK]; rfl

theorem EuclideanFieldCompositionStatement_of_residuals
    (hbridge : EuclideanBridgeDisintegrationStatement)
    (hact : EuclideanFieldActionCarrierStatement) :
    SFLean.Full.Contrib.UFK.EuclideanFieldCompositionStatement :=
  EuclideanFieldCompositionStatement_of_kernel_nodes hbridge hact
    (EuclideanFieldFubiniStatement_of_bridge_and_action hbridge hact)

end SFLean.Full.W.UFK12S
