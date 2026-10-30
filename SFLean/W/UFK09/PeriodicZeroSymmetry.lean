module

public import SFLean.W.UFK09.PeriodicKernelReversal
public import SFLean.Full.Contrib.UFK09.PeriodicKernelHermitian
public import SFLean.W.HFKA06.KernelIntegrability

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate

namespace SFLean.Full.W.UFK09
open SFLean.Full.Contrib.BHYP
open SFLean.Full.Contrib.HFKA05
open SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.UFK09

theorem PeriodicZeroSymmetryStatement_of_kernel_hermitian
    (hK : PeriodicZeroKernelHermitianStatement) :
    PeriodicZeroSymmetryStatement := by
  intro ι hι hdeq L κ hκ G hG P hpair hzero t ht
  letI : IsFiniteMeasure (periodicLaw ι L) :=
    SFLean.Full.W.HFKA06.periodicLaw_finite ι L
  letI : SFinite (periodicLaw ι L) := inferInstance
  by_cases ht0 : t = 0
  · rw [ht0, hzero 0 le_rfl]
    exact IsSelfAdjoint.one
      (Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ]
        Operators.physicalSpace (periodicFormDomain ι L G))
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    have hpfg := (hpair t htpos f g).2
    have hpgf := (hpair t htpos g f).2
    have hswap : ∀ z : Periodic ι L × Periodic ι L,
        kernelPair (periodicLaw ι L)
            (periodicKernel ι L κ G (fun _ => 0) ⟨t, htpos⟩) g f z =
          star (kernelPair (periodicLaw ι L)
            (periodicKernel ι L κ G (fun _ => 0) ⟨t, htpos⟩) f g z.swap) := by
      intro z
      simp only [kernelPair, Prod.swap, star_mul, star_star]
      rw [hK ι L κ hκ G hG t htpos z.2 z.1]
      simp only [star_star]
      ring
    have hint :
        (∫ z, kernelPair (periodicLaw ι L)
          (periodicKernel ι L κ G (fun _ => 0) ⟨t, htpos⟩) g f z
          ∂((periodicLaw ι L).prod (periodicLaw ι L))) =
        star (∫ z, kernelPair (periodicLaw ι L)
          (periodicKernel ι L κ G (fun _ => 0) ⟨t, htpos⟩) f g z
          ∂((periodicLaw ι L).prod (periodicLaw ι L))) := by
      calc
        _ = ∫ z, star (kernelPair (periodicLaw ι L)
            (periodicKernel ι L κ G (fun _ => 0) ⟨t, htpos⟩) f g z.swap)
              ∂((periodicLaw ι L).prod (periodicLaw ι L)) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hswap
        _ = star (∫ z, kernelPair (periodicLaw ι L)
            (periodicKernel ι L κ G (fun _ => 0) ⟨t, htpos⟩) f g z.swap
              ∂((periodicLaw ι L).prod (periodicLaw ι L))) := by
          simpa only [RCLike.star_def] using
            (integral_conj
              (f := fun z : Periodic ι L × Periodic ι L =>
                kernelPair (periodicLaw ι L)
                  (periodicKernel ι L κ G (fun _ => 0) ⟨t, htpos⟩) f g z.swap))
        _ = star (∫ z, kernelPair (periodicLaw ι L)
            (periodicKernel ι L κ G (fun _ => 0) ⟨t, htpos⟩) f g z
              ∂((periodicLaw ι L).prod (periodicLaw ι L))) := by
          congr 1
          exact integral_prod_swap _
    calc
      inner ℂ (P t f) g = star (inner ℂ g (P t f)) := by
        simpa only [RCLike.star_def] using (inner_conj_symm (P t f) g).symm
      _ = star (∫ z, kernelPair (periodicLaw ι L)
          (periodicKernel ι L κ G (fun _ => 0) ⟨t, htpos⟩) f g z
          ∂((periodicLaw ι L).prod (periodicLaw ι L))) := by rw [hpfg]
      _ = ∫ z, kernelPair (periodicLaw ι L)
          (periodicKernel ι L κ G (fun _ => 0) ⟨t, htpos⟩) g f z
          ∂((periodicLaw ι L).prod (periodicLaw ι L)) := hint.symm
      _ = inner ℂ f (P t g) := hpgf.symm

theorem PeriodicZeroSymmetryStatement_of_residuals
    (hK : PeriodicZeroKernelHermitianStatement)
    : PeriodicZeroSymmetryStatement :=
  PeriodicZeroSymmetryStatement_of_kernel_hermitian hK

theorem periodicZeroKernelHermitian_holds : PeriodicZeroKernelHermitianStatement := by
  intro ι hι hdeq L κ hκ G hG t ht x y
  exact periodicZeroKernel_hermitian ι L κ hκ G hG ⟨t, ht⟩ x y

theorem PeriodicZeroSymmetryStatement_holds : PeriodicZeroSymmetryStatement :=
  PeriodicZeroSymmetryStatement_of_kernel_hermitian periodicZeroKernelHermitian_holds

end SFLean.Full.W.UFK09
