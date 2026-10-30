module

public import SFLean.Full.Contrib.ACAL37.KernelNodes
public import SFLean.W.RESID208.Rectangles

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.W.RESID208

open SFLean.Full.Thermal.Energy

theorem CovarianceKernelStatement_holds :
    SFLean.Full.Contrib.ACAL37.CovarianceKernelStatement := by
  intro Ω mΩ μ hμ g j r v F hv hF hr ρ hρ hpair
  letI : SigmaFinite μ := hμ
  letI := THX002.configLaw_sigmaFinite g j
  have hspectral : spectralStateValid ρ :=
    ⟨hρ.1, hρ.2.1, fun k hk => (hρ.2.2.1 k hk).2, hρ.2.2.2⟩
  have heq : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel ρ X Y = ∫ z, F z X * star (F z Y) ∂μ := by
    apply RESID04.local_kernel_eq_of_rectangles
      (f := fun P : Config j × Config j => stateKernel ρ P.1 P.2)
      (h := fun P : Config j × Config j => ∫ z, F z P.1 * star (F z P.2) ∂μ)
    · intro s t hs hνs ht hνt
      exact (RESID04.state_kernel_rectangle hspectral s t hs hνs ht hνt).1
    · intro s t hs hνs ht hνt
      exact (representative_rectangle hv.fst hF hr s t hs hνs ht hνt).1
    · intro s t hs hνs ht hνt
      rw [(RESID04.state_kernel_rectangle hspectral s t hs hνs ht hνt).2,
        (representative_rectangle hv.fst hF hr s t hs hνs ht hνt).2]
      exact hpair _ _
  filter_upwards [RESID10.representative_kernel_integrable hv.fst hF hr, heq] with X hi hX
  filter_upwards [hi, hX] with Y hY he
  exact ⟨hY, he⟩

end SFLean.Full.W.RESID208
