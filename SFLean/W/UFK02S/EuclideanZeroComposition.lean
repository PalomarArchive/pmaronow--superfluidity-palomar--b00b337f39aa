module

public import SFLean.W.UFK02S.BridgeSurvival
public import SFLean.W.UFK02S.KernelAction
public import SFLean.Full.Contrib.UFK.EuclideanZeroLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK02S

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem kernel_row_integrable {G : Set (Euclidean ι)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (β : Duration) (X : Euclidean ι) :
    Integrable (zeroKernel G β X) (euclideanLaw ι) := by
  have hm : AEStronglyMeasurable (zeroKernel G β X) (euclideanLaw ι) :=
    (HFKA03.zeroKernel_measurable hG β).of_uncurry_left.aestronglyMeasurable
  have hmem := supported_memLp hG hb (zeroKernel G β X) hm (kernelBound ι β)
    (kernel_norm_le_bound hG β X) (zeroKernel_zero_right G β X)
  have hs : hmem.toLp (zeroKernel G β X) ∈ HFKA02.Space ι G := by
    apply (HFKA02.space_eq_supported hG).ge
    filter_upwards [hmem.coeFn_toLp] with Y hY
    intro hy
    exact hY.trans (zeroKernel_zero_right G β X Y hy)
  exact (space_integrable hG hb ⟨hmem.toLp _, hs⟩).congr hmem.coeFn_toLp

theorem kernel_triple_integrable {G : Set (Euclidean ι)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (s t : Duration)
    (f : HFKA02.Space ι G) (X : Euclidean ι) :
    Integrable (fun z : Euclidean ι × Euclidean ι =>
      zeroKernel G s X z.1 * (zeroKernel G t z.1 z.2 * (f : EuclideanL2 ι) z.2))
      ((euclideanLaw ι).prod (euclideanLaw ι)) := by
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hi := (kernel_row_integrable hG hb s X).mul_prod (space_integrable hG hb f)
  have hk := (HFKA03.zeroKernel_measurable hG t).aestronglyMeasurable
    (μ := (euclideanLaw ι).prod (euclideanLaw ι))
  convert hi.mul_bdd hk (Eventually.of_forall fun z => kernel_norm_le_bound hG t z.1 z.2) using 1
  funext z
  ring

theorem EuclideanZeroCompositionStatement_holds :
    SFLean.Full.Contrib.UFK.EuclideanZeroCompositionStatement := by
  intro ι _ _ G hG hb P hpair hz s t hs ht
  rcases eq_or_lt_of_le hs with rfl | hs
  · rw [zero_add, hz 0 le_rfl]
    apply ContinuousLinearMap.ext
    intro f
    simp
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [add_zero, hz 0 le_rfl]
    apply ContinuousLinearMap.ext
    intro f
    simp
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [pairing_action_ae hG hb P hpair (s+t) (add_pos hs ht) f,
    pairing_action_ae hG hb P hpair s hs (P t f)] with X hst hcomp
  change (P (s+t) f : EuclideanL2 ι) X = (P s (P t f) : EuclideanL2 ι) X
  rw [hst, hcomp]
  symm
  calc
    _ = ∫ Y, zeroKernel G ⟨s, hs⟩ X Y *
        (∫ Z, zeroKernel G ⟨t, ht⟩ Y Z * (f : EuclideanL2 ι) Z ∂euclideanLaw ι)
          ∂euclideanLaw ι := by
      apply integral_congr_ae
      filter_upwards [pairing_action_ae hG hb P hpair t ht f] with Y hY
      rw [hY]
    _ = ∫ Y, ∫ Z, zeroKernel G ⟨s, hs⟩ X Y *
        (zeroKernel G ⟨t, ht⟩ Y Z * (f : EuclideanL2 ι) Z)
          ∂euclideanLaw ι ∂euclideanLaw ι := by simp_rw [integral_const_mul]
    _ = ∫ Z, ∫ Y, zeroKernel G ⟨s, hs⟩ X Y *
        (zeroKernel G ⟨t, ht⟩ Y Z * (f : EuclideanL2 ι) Z)
          ∂euclideanLaw ι ∂euclideanLaw ι :=
      integral_integral_swap (kernel_triple_integrable hG hb ⟨s, hs⟩ ⟨t, ht⟩ f X)
    _ = ∫ Z, (∫ Y, zeroKernel G ⟨s, hs⟩ X Y * zeroKernel G ⟨t, ht⟩ Y Z
          ∂euclideanLaw ι) * (f : EuclideanL2 ι) Z ∂euclideanLaw ι := by
      simp_rw [← mul_assoc, integral_mul_const]
    _ = _ := by
      simp_rw [zeroKernel_convolution ι G hG ⟨s, hs⟩ ⟨t, ht⟩]
      rfl

end SFLean.Full.W.UFK02S
