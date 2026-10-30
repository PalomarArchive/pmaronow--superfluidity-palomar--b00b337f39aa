module

public import SFLean.W.HFKA07.Kernel
public import SFLean.W.CC01.CFK.Transition

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA07
open Operators Contrib.BHYP Defs

variable {N : ℕ}

theorem bose_integral_eq_labelled (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : Paths.Duration)
    (f : containerSpace N U a) (X : Ambient N) :
    (∫ Y, Fix2.OP.containerKernel N U a t.val X Y * (f : ContainerL2 N) Y ∂ambientLaw N) =
      ∫ Y, ((CC01.CFK.labelledMass N U a t X Y).toReal : ℂ) *
        (f : ContainerL2 N) Y ∂ambientLaw N := by
  have hi := F2OP008.containerSpace_integrable N U a hU hb f
  have hsym := (OPW010.carrier_subset_physical N U a hU f.property).2
  have hp (σ : Equiv.Perm (Fin N)) :
      (∫ Y, ((CC01.CFK.labelledMass N U a t X (ambientPermute σ Y)).toReal : ℂ) *
        (f : ContainerL2 N) Y ∂ambientLaw N) =
      ∫ Y, ((CC01.CFK.labelledMass N U a t X Y).toReal : ℂ) *
        (f : ContainerL2 N) Y ∂ambientLaw N := by
    calc
      _ = ∫ Y, ((CC01.CFK.labelledMass N U a t X (ambientPermute σ Y)).toReal : ℂ) *
          (f : ContainerL2 N) (ambientPermute σ Y) ∂ambientLaw N := by
        apply integral_congr_ae
        filter_upwards [hsym σ] with Y hY
        rw [hY]
      _ = _ := (OPW010.permutation_preserves σ).integral_comp
        (OPW010.permutation σ).toHomeomorph.measurableEmbedding
        (fun Y => ((CC01.CFK.labelledMass N U a t X Y).toReal : ℂ) * (f : ContainerL2 N) Y)
  simp_rw [CC01.CFK.bose_kernel_expansion, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun σ _ =>
    CC01.CFK.labelled_mul_integrable N U a hU t _ hi X σ)]
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_mul]

theorem labelled_pairing_integrable (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : Paths.Duration) (f g : containerSpace N U a) :
    Integrable (kernelPair (ambientLaw N)
      (euclideanKernel (Direction N) (fun _ => 1) (containerAllowed N U a) (fun _ => 0) t)
      f g) ((ambientLaw N).prod (ambientLaw N)) := by
  let : SigmaFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  have hg := F2OP008.containerSpace_integrable N U a hU hb g
  have hgs : Integrable (fun X => star ((g : ContainerL2 N) X)) (ambientLaw N) :=
    hg.norm.mono' hg.aestronglyMeasurable.star
      (Filter.Eventually.of_forall fun X => (norm_star _).le)
  have hi := hgs.mul_prod (F2OP008.containerSpace_integrable N U a hU hb f)
  let K : Ambient N × Ambient N → ℂ := fun z =>
    ((CC01.CFK.labelledMass N U a t z.1 z.2).toReal : ℂ)
  have hm : AEStronglyMeasurable K ((ambientLaw N).prod (ambientLaw N)) :=
    (Complex.measurable_ofReal.comp
      (CC01.CFK.labelledMass_measurable N U a hU t).ennreal_toReal).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂((ambientLaw N).prod (ambientLaw N)),
      ‖K z‖ ≤ (Paths.endpointWeight N t 0 0).toReal := by
    apply Filter.Eventually.of_forall
    intro z
    simp only [K, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (PATH005.endpoint_weight_ne_top N t 0 0)
      (PATH005.euclidean_bridge_le N t _ _ _)
  convert hi.mul_bdd hm hbound using 1
  funext z
  simp only [kernelPair, euclideanKernel_labelledMass U a hU]
  dsimp only [K]
  ring

theorem kernelPair_eq_container (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : Paths.Duration) (f g : containerSpace N U a) :
    (∫ z, kernelPair (ambientLaw N)
      (euclideanKernel (Direction N) (fun _ => 1) (containerAllowed N U a) (fun _ => 0) t)
      f g z ∂((ambientLaw N).prod (ambientLaw N))) =
      inner ℂ g (CC01.CFK.transition N U a hU hb t.val f) := by
  let : SigmaFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  rw [CC01.CFK.transition_pairing N U a hU hb t.val t.property f g]
  rw [integral_prod _ (labelled_pairing_integrable U a hU hb t f g),
    integral_prod _ (F2OP008.containerKernel_pairing_integrable N U a hU hb t.val t.property f g)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro X
  simp only [kernelPair, euclideanKernel_labelledMass U a hU, mul_assoc]
  rw [integral_const_mul, integral_const_mul, bose_integral_eq_labelled U a hU hb t f X]

end SFLean.Full.W.HFKA07
