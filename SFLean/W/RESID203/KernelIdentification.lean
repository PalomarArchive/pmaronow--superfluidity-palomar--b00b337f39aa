module

public import SFLean.W.RESID203.ScalarKernel
public import SFLean.W.RESID203.SliceRepresentatives

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.RESID203

open SFLean.Full.Thermal.Energy

theorem slice_kernel_append {g : Geometry} {i k : ℕ}
    {σ : State g (i+k)} (hσ : spectralStateValid σ)
    {ρ : State g i} (hρ : spectralStateValid ρ)
    (hp : ∀ u v : Scalar g i, statePair ρ u v =
      ∫ z, inner ℂ u (THX006.sliceEnsemble g i k σ z).1 *
        inner ℂ (THX006.sliceEnsemble g i k σ z).1 v
        ∂Measure.count.prod (configLaw g k)) :
    ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i,
      stateKernel ρ X Y =
        ∫ Z, stateKernel σ (Fin.append X Z) (Fin.append Y Z) ∂configLaw g k := by
  let := THW008.configLaw_sigmaFinite g k
  let := THW008.configLaw_sigmaFinite g i
  have hv := sliceEnsemble_scalar_memLp hσ
  have hF := sliceRepresentative_measurable g i k σ
  have hrep := sliceRepresentative_coe g i k σ
  have heq := scalar_covariance_kernel hv hF hrep hρ hp
  have hi := RESID10.representative_kernel_integrable hv hF hrep
  filter_upwards [heq, hi] with X hX hiX
  filter_upwards [hX, hiX] with Y hY hiY
  rw [hY, RESID10.integral_count_kernel hiY]
  simp_rw [sliceRepresentative_gram σ hσ.1 X Y]

theorem SliceKernelIdentificationStatement_holds :
    SFLean.Full.Contrib.ACAL20.SliceKernelIdentificationStatement := by
  intro g i k σ hσ ρ hρ hp
  filter_upwards [slice_kernel_append hσ hρ hp] with X hX
  filter_upwards [hX] with Y hY
  have htransport (d : ℕ) (hd : d = k) (he : i + d = i + k) :
      (∫ Z : Config d, stateKernel σ
        (Fin.append X Z ∘ Fin.cast he.symm)
        (Fin.append Y Z ∘ Fin.cast he.symm) ∂configLaw g d) =
      ∫ Z : Config k, stateKernel σ (Fin.append X Z) (Fin.append Y Z) ∂configLaw g k := by
    subst d
    rfl
  exact hY.trans (htransport (i+k-i) (Nat.add_sub_cancel_left i k)
    (Nat.add_sub_of_le (Nat.le_add_right i k))).symm

end SFLean.Full.W.RESID203
