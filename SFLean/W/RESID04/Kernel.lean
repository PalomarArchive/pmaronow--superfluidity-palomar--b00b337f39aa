module

public import SFLean.W.RESID04.Fubini
public import SFLean.W.RESID04.StateTests
public import SFLean.W.RESID04.Separation

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.W.RESID04

open SFLean.Full.Thermal.Energy

theorem CovarianceKernelStatement_holds :
    SFLean.Full.Contrib.ACAL44.CovarianceKernelStatement := by
  intro g r j v hv hm τ hτ hpair
  have := THX002.configLaw_sigmaFinite g j
  have hspectral : spectralStateValid τ :=
    ⟨hτ.1, hτ.2.1, fun k hk => (hτ.2.2.1 k hk).2, hτ.2.2.2⟩
  have heq : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel τ X Y = ∫ Z, (v Z).1 X * star ((v Z).1 Y) ∂configLaw g j := by
    apply local_kernel_eq_of_rectangles
      (f := fun P : Config j × Config j => stateKernel τ P.1 P.2)
      (h := fun P : Config j × Config j =>
        ∫ Z, (v Z).1 P.1 * star ((v Z).1 P.2) ∂configLaw g j)
    · intro s t hs hμs ht hμt
      exact (state_kernel_rectangle hspectral s t hs hμs ht hμt).1
    · intro s t hs hμs ht hμt
      exact (covariance_kernel_rectangle hv hm s t hs hμs ht hμt).1
    · intro s t hs hμs ht hμt
      rw [(state_kernel_rectangle hspectral s t hs hμs ht hμt).2,
        (covariance_kernel_rectangle hv hm s t hs hμs ht hμt).2]
      exact hpair _ _
  filter_upwards [ensemble_product_integrable hv hm, heq] with X hi hX
  filter_upwards [hi, hX] with Y hY he
  exact ⟨hY, he⟩

end SFLean.Full.W.RESID04
