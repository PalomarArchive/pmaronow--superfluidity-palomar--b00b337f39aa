module

public import SFLean.W.LTX021.KernelTools

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.CC01.Dens

theorem measurable_finite_lintegral {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (R : A → Measure B) (hR : Measurable R) (hfin : ∀ a, IsFiniteMeasure (R a)) :
    ∀ f : A × B → ℝ≥0∞, Measurable f →
      Measurable (fun a => ∫⁻ b, f (a,b) ∂(R a)) := by
  apply Measurable.ennreal_induction
  · intro c S hS
    have he (a : A) : (∫⁻ b, S.indicator (fun _ => c) (a,b) ∂(R a)) =
        c * R a (Prod.mk a ⁻¹' S) := by
      exact lintegral_indicator_const (hS.preimage measurable_prodMk_left) c
    simp_rw [he]
    exact measurable_const.mul (SFLean.Full.W.LTX021.measurable_fiber_eval R hR hfin hS)
  · intro f g _ hf _ hif hig
    have he (a : A) : (∫⁻ b, (f + g) (a,b) ∂(R a)) =
        (∫⁻ b, f (a,b) ∂(R a)) + ∫⁻ b, g (a,b) ∂(R a) := by
      exact lintegral_add_left (hf.comp measurable_prodMk_left) _
    simp_rw [he]
    exact hif.add hig
  · intro f hf hm hi
    have he (a : A) : (∫⁻ b, (⨆ n, f n) (a,b) ∂(R a)) =
        ⨆ n, ∫⁻ b, f n (a,b) ∂(R a) := by
      simp only [iSup_apply]
      exact lintegral_iSup (fun n => (hf n).comp measurable_prodMk_left)
        (fun i j hij b => hm hij (a,b))
    convert Measurable.iSup hi using 1
    funext a
    simpa only [iSup_apply] using he a

end SFLean.Full.W.CC01.Dens
