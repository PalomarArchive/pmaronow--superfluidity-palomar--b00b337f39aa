module

public import SFLean.W.ROUTE.CovarianceRows
public import SFLean.W.RESID04.Kernel

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.W.ROUTE

open SFLean.Full.Thermal.Energy

theorem CovarianceKernelStatementV3_holds :
    SFLean.Full.Contrib.ROUTE.CovarianceKernelStatementV3 := by
  intro g r j v hv K hm hrep τ hτ hpair
  have := THX002.configLaw_sigmaFinite g j
  have hspectral : spectralStateValid τ :=
    ⟨hτ.1, hτ.2.1, fun k hk => (hτ.2.2.1 k hk).2, hτ.2.2.2⟩
  have heq : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel τ X Y = ∫ Z, K (Z, X) * star (K (Z, Y)) ∂configLaw g j := by
    apply RESID04.local_kernel_eq_of_rectangles
      (f := fun P : Config j × Config j => stateKernel τ P.1 P.2)
      (h := fun P : Config j × Config j =>
        ∫ Z, K (Z, P.1) * star (K (Z, P.2)) ∂configLaw g j)
    · intro s t hs hμs ht hμt
      exact (RESID04.state_kernel_rectangle hspectral s t hs hμs ht hμt).1
    · intro s t hs hμs ht hμt
      exact (kernel_rectangle hv hm hrep s t hs hμs ht hμt).1
    · intro s t hs hμs ht hμt
      rw [(RESID04.state_kernel_rectangle hspectral s t hs hμs ht hμt).2,
        (kernel_rectangle hv hm hrep s t hs hμs ht hμt).2]
      exact hpair _ _
  filter_upwards [kernel_product_integrable hv hm hrep, heq] with X hi hX
  filter_upwards [hi, hX] with Y hY he
  exact ⟨hY, he⟩

end SFLean.Full.W.ROUTE
