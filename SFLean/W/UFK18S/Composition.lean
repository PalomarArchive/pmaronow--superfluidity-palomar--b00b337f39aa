module

public import SFLean.W.UFK18S.Support

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK18S

open Contrib.BHYP

theorem PeriodicFieldCompositionStatement_of_residuals
    (hdensity : Contrib.UFK18S.PeriodicSupportedCarrierStatement)
    (hconvolution : Contrib.UFK18S.PeriodicFieldKernelConvolutionStatement) :
    Contrib.UFK.PeriodicFieldCompositionStatement := by
  intro ι _ _ L κ hκ G hG _ V hV M hM hbound P hpair hnegative s t hs ht
  by_cases hs0 : s = 0
  · subst s
    ext f
    simp [hnegative 0 le_rfl]
  by_cases ht0 : t = 0
  · subst t
    ext f
    simp [hnegative 0 le_rfl]
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let S : Defs.Paths.Duration := ⟨s, hspos⟩
  let T : Defs.Paths.Duration := ⟨t, htpos⟩
  let := HFKA06.periodicLaw_finite ι L
  have haction (r : Defs.Paths.Duration)
      (u : Operators.physicalSpace (periodicFormDomain ι L G)) :
      (P r.val u : PeriodicL2 ι L) =ᵐ[periodicLaw ι L]
        kernelRow (periodicLaw ι L) (periodicKernel ι L κ G V r) u := by
    obtain ⟨C, _, hb⟩ := periodicKernel_uniform_bound ι L κ hκ G hG V hV M hM hbound r
    have hm := measurable_periodicKernel ι L κ hκ G hG V hV M hM hbound r
    exact represented_kernelRow (periodicLaw ι L) hm hb (periodicFormDomain ι L G)
      (P r.val) (fun f g => (hpair r.val r.property f g).2) u
      (periodic_kernelRow_mem_carrier ι L hdensity κ G hG V r u
        (kernelRow_memLp (periodicLaw ι L) hm hb u))
  have hconv := hconvolution ι L κ hκ G hG V hV M hM hbound S T
    (periodicKernel_product_integrable ι L κ hκ G hG V hV M hM hbound S T)
  obtain ⟨C, _, hbS⟩ := periodicKernel_uniform_bound ι L κ hκ G hG V hV M hM hbound S
  obtain ⟨D, _, hbT⟩ := periodicKernel_uniform_bound ι L κ hκ G hG V hV M hM hbound T
  have hmS := measurable_periodicKernel ι L κ hκ G hG V hV M hM hbound S
  have hmT := measurable_periodicKernel ι L κ hκ G hG V hV M hM hbound T
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [haction (Defs.Paths.addDuration S T) f, haction S (P t f),
    Measure.ae_ae_of_ae_prod hconv] with x hx hy hz
  change (P (s+t) f : PeriodicL2 ι L) x = (P s (P t f) : PeriodicL2 ι L) x
  dsimp only [S, T, Defs.Paths.addDuration] at hx hy
  rw [hx, hy]
  calc
    _ = ∫ z, (∫ y, periodicKernel ι L κ G V S x y *
        periodicKernel ι L κ G V T y z ∂periodicLaw ι L) *
          (f : PeriodicL2 ι L) z ∂periodicLaw ι L := by
      apply integral_congr_ae
      filter_upwards [hz] with z hz
      simpa only [S, T, Defs.Paths.addDuration] using
        congrArg (fun a : ℂ => a * (f : PeriodicL2 ι L) z) hz.symm
    _ = ∫ y, periodicKernel ι L κ G V S x y *
        kernelRow (periodicLaw ι L) (periodicKernel ι L κ G V T) f y
          ∂periodicLaw ι L :=
      (kernelRow_convolution (periodicLaw ι L) hmS hmT hbS hbT f x).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [haction T f] with y hy
      simpa only [T] using
        congrArg (fun a : ℂ => periodicKernel ι L κ G V S x y * a) hy.symm

end SFLean.Full.W.UFK18S
