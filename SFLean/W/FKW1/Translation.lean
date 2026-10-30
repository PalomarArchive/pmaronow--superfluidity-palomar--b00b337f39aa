module

public import SFLean.W.FKW1.ConvolutionBounds
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.FKW1

def translation (N : ℕ) (Y : Ambient N) : ContainerL2 N →ₗᵢ[ℂ] ContainerL2 N :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun X => X - Y) (by
    let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
    exact measurePreserving_sub_right (ambientLaw N) Y)

theorem translation_ae (N : ℕ) (Y : Ambient N) (g : ContainerL2 N) :
    translation N Y g =ᵐ[ambientLaw N] fun X => g (X - Y) :=
  Lp.coeFn_compMeasurePreserving g _

theorem translation_zero (N : ℕ) (g : ContainerL2 N) : translation N 0 g = g := by
  apply Lp.ext
  simpa only [sub_zero] using translation_ae N 0 g

theorem translation_continuous (N : ℕ) (g : ContainerL2 N) :
    Continuous (fun Y => translation N Y g) := by
  let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
  let T (Y : Ambient N) : C(Ambient N, Ambient N) := ⟨fun X => X - Y, by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun P : Ambient N × Ambient N => P.2 - P.1)
    fun_prop)
  exact (continuous_const : Continuous (fun _ : Ambient N => g)).compMeasurePreservingLp hT
    (fun Y => measurePreserving_sub_right (ambientLaw N) Y) (by norm_num)

theorem translation_error_integral (N : ℕ) (Y : Ambient N) (g : ContainerL2 N) :
    (∫⁻ X, ENNReal.ofReal (‖g (X - Y) - g X‖ ^ 2) ∂ambientLaw N) =
      ENNReal.ofReal (‖translation N Y g - g‖ ^ 2) := by
  have hm : MemLp (fun X => g (X - Y) - g X) 2 (ambientLaw N) := by
    let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
    exact ((Lp.memLp g).comp_measurePreserving (measurePreserving_sub_right (ambientLaw N) Y)).sub
      (Lp.memLp g)
  have he : hm.toLp (fun X => g (X - Y) - g X) = translation N Y g - g := by
    apply Lp.ext
    filter_upwards [hm.coeFn_toLp, translation_ae N Y g,
      Lp.coeFn_sub (translation N Y g) g] with X h1 h2 h3
    rw [h1, h3, Pi.sub_apply, h2]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    (Eventually.of_forall fun X => sq_nonneg _), ← OAI.HardSphere.norm_sq_toLp_eq_integral hm, he]

end SFLean.Full.W.FKW1
