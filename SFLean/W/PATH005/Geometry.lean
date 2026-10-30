module

public import SFLean.W.PATH005.Kernel

@[expose] public section

/-! Bounded configuration volume and positive self-bridge survival in open containers. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH005
open SFLean.Full.Defs.Paths

theorem configuration_open_pos (N : ℕ) (U : Set (Start N))
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < configurationLebesgue N U := by
  let : Measure.IsOpenPosMeasure euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  let : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  unfold configurationLebesgue
  exact hU.measure_pos _ hne

theorem container_allowed_bounded (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : Bornology.IsBounded Ω) : Bornology.IsBounded (containerAllowed N L a Ω) := by
  have hcompact : IsCompact ((fun x : R3 => L.val • x) '' closure Ω) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ.closure).image (by fun_prop)
  have hdilated : Bornology.IsBounded (dilatedContainer Ω L) :=
    hcompact.isBounded.subset (image_mono subset_closure)
  apply (Bornology.IsBounded.pi (fun _ : Fin N => hdilated)).subset
  intro X hX i _
  exact hX.1 i

theorem container_allowed_measure_lt_top (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : Bornology.IsBounded Ω) :
    configurationLebesgue N (containerAllowed N L a Ω) < ⊤ := by
  let : IsFiniteMeasureOnCompacts euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  let : IsFiniteMeasureOnCompacts (configurationLebesgue N) := by
    unfold configurationLebesgue
    infer_instance
  exact (container_allowed_bounded N L a Ω hΩ).measure_lt_top

theorem self_bridge_survival_pos (hdomain : DomainMeasurableStatement)
    (hsmall : BridgeSmallBallStatement) (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (β : Duration) (hΩ : IsOpen Ω) (X : Start N) (hX : X ∈ containerAllowed N L a Ω) :
    0 < euclideanBridge N β X X (containerSurvives N L a Ω) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hdomain.2 N L a Ω hΩ).1 X hX
  have hsub : {x : ContainerPath N | ∀ t : Time, ∀ i, ‖x t i - X i‖ < ε} ⊆
      containerSurvives N L a Ω := by
    intro x hx t
    apply hball
    apply (dist_pi_lt_iff hε).2
    intro i
    simpa only [dist_eq_norm] using hx t i
  have hprob : 0 < normalizedEuclideanBridge N β X X (containerSurvives N L a Ω) :=
    (hsmall N β X ε hε).trans_le (measure_mono hsub)
  rw [euclideanBridge, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (endpoint_weight_pos N β X X).ne' hprob.ne'

end SFLean.Full.W.PATH005
