module

public import SFLean.W.HFKA01.ConvolutionBounds
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01


def translation (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Euclidean ι) : EuclideanL2 ι →ₗᵢ[ℂ] EuclideanL2 ι :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun X => X - Y) (by
    let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
    exact measurePreserving_sub_right (euclideanLaw ι) Y)

theorem translation_ae (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Euclidean ι) (g : EuclideanL2 ι) :
    translation ι Y g =ᵐ[euclideanLaw ι] fun X => g (X - Y) :=
  Lp.coeFn_compMeasurePreserving g _

theorem translation_zero (ι : Type) [Fintype ι] [DecidableEq ι] (g : EuclideanL2 ι) : translation ι 0 g = g := by
  apply Lp.ext
  simpa only [sub_zero] using translation_ae ι 0 g

theorem translation_continuous (ι : Type) [Fintype ι] [DecidableEq ι] (g : EuclideanL2 ι) :
    Continuous (fun Y => translation ι Y g) := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  let T (Y : Euclidean ι) : C(Euclidean ι, Euclidean ι) := ⟨fun X => X - Y, by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun P : Euclidean ι × Euclidean ι => P.2 - P.1)
    fun_prop)
  exact (continuous_const : Continuous (fun _ : Euclidean ι => g)).compMeasurePreservingLp hT
    (fun Y => measurePreserving_sub_right (euclideanLaw ι) Y) (by norm_num)

theorem translation_error_integral (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Euclidean ι) (g : EuclideanL2 ι) :
    (∫⁻ X, ENNReal.ofReal (‖g (X - Y) - g X‖ ^ 2) ∂euclideanLaw ι) =
      ENNReal.ofReal (‖translation ι Y g - g‖ ^ 2) := by
  have hm : MemLp (fun X => g (X - Y) - g X) 2 (euclideanLaw ι) := by
    let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
    exact ((Lp.memLp g).comp_measurePreserving (measurePreserving_sub_right (euclideanLaw ι) Y)).sub
      (Lp.memLp g)
  have he : hm.toLp (fun X => g (X - Y) - g X) = translation ι Y g - g := by
    apply Lp.ext
    filter_upwards [hm.coeFn_toLp, translation_ae ι Y g,
      Lp.coeFn_sub (translation ι Y g) g] with X h1 h2 h3
    rw [h1, h3, Pi.sub_apply, h2]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    (Eventually.of_forall fun X => sq_nonneg _), ← OAI.HardSphere.norm_sq_toLp_eq_integral hm, he]


end SFLean.Full.W.HFKA01
