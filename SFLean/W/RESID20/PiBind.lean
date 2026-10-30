module

public import SFLean.W.LTX021.KernelTools
public import SFLean.W.F2SAN005.PiIntegration

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID20

theorem pi_bind {ι A B : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace B]
    (μ : ι → Measure A) [∀ i, SigmaFinite (μ i)]
    (K : ι → A → Measure B) (hK : ∀ i, Measurable (K i))
    (hfinite : ∀ i a, IsFiniteMeasure (K i a))
    [∀ i, SigmaFinite ((μ i).bind (K i))] :
    Measure.pi (fun i => (μ i).bind (K i)) =
      (Measure.pi μ).bind (fun a => Measure.pi (fun i => K i (a i))) := by
  classical
  have hpi : Measurable (fun a : ι → A => Measure.pi (fun i => K i (a i))) :=
    SFLean.Full.W.LTX021.measurable_pi_finite _
      (fun i => (hK i).comp (measurable_pi_apply i)) (fun a i => hfinite i (a i))
  apply Measure.pi_eq
  intro s hs
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) hpi.aemeasurable]
  have he (a : ι → A) : (Measure.pi (fun i => K i (a i))) (univ.pi s) =
      ∏ i, K i (a i) (s i) := by
    let : ∀ i, IsFiniteMeasure (K i (a i)) := fun i => hfinite i (a i)
    exact Measure.pi_pi _ _
  simp_rw [he]
  rw [SFLean.Full.W.F2SAN005.lintegral_pi_prod μ (fun i x => K i x (s i)) (fun i =>
    (Measure.measurable_coe (hs i)).comp (hK i))]
  apply Finset.prod_congr rfl
  intro i _
  exact (Measure.bind_apply (hs i) (hK i).aemeasurable).symm

theorem lintegral_pi_bind {ι A B : Type*} [Fintype ι]
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : ι → Measure A) [∀ i, SigmaFinite (μ i)]
    (K : ι → A → Measure B) (hK : ∀ i, Measurable (K i))
    (hfinite : ∀ i a, IsFiniteMeasure (K i a))
    [∀ i, SigmaFinite ((μ i).bind (K i))]
    (F : (ι → B) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ b, F b ∂Measure.pi (fun i => (μ i).bind (K i))) =
      ∫⁻ a, ∫⁻ b, F b ∂Measure.pi (fun i => K i (a i)) ∂Measure.pi μ := by
  rw [pi_bind μ K hK hfinite]
  exact Measure.lintegral_bind
    (SFLean.Full.W.LTX021.measurable_pi_finite _
      (fun i => (hK i).comp (measurable_pi_apply i))
      (fun a i => hfinite i (a i))).aemeasurable hF.aemeasurable

end SFLean.Full.W.RESID20
