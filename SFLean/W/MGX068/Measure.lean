module

public import SFLean.Full.Magnetic.KernelNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.MGX068
open SFLean.Full.Defs

theorem realLebesgue_eq : Operators.realLebesgue =
    (MeasureSpace.volume : Measure ℝ) := rfl

theorem circleLaw_eq (L : Paths.Length) : Operators.circleLaw L =
    (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  unfold Operators.circleLaw
  rw [realLebesgue_eq, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem qmp_fin_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ (n : ℕ) (μ : Fin n → Measure α) (ν : Fin n → Measure β)
      [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
      (f : Fin n → α → β),
      (∀ i, Measure.QuasiMeasurePreserving (f i) (μ i) (ν i)) →
      Measure.QuasiMeasurePreserving (fun x i => f i (x i)) (Measure.pi μ) (Measure.pi ν) := by
  intro n
  induction n with
  | zero =>
    intro μ ν _ _ f hf
    exact (measurePreserving_pi μ ν (fun i => Fin.elim0 i)).quasiMeasurePreserving
  | succ n ih =>
    intro μ ν _ _ f hf
    let eβ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => β) 0
    have hα := measurePreserving_piFinSuccAbove μ 0
    have hβ := measurePreserving_piFinSuccAbove ν 0
    have ht := ih (fun i => μ ((0 : Fin (n+1)).succAbove i))
      (fun i => ν ((0 : Fin (n+1)).succAbove i))
      (fun i => f ((0 : Fin (n+1)).succAbove i))
      (fun i => hf ((0 : Fin (n+1)).succAbove i))
    have h := ((hβ.symm eβ).quasiMeasurePreserving.comp
      (QuasiMeasurePreserving.prodMap (hf 0) ht)).comp
      hα.quasiMeasurePreserving
    convert h using 1
    funext x
    apply eβ.injective
    simp only [Function.comp_apply, eβ, MeasurableEquiv.apply_symm_apply]
    rfl

theorem circle_projection_qmp (L : Paths.Length) :
    Measure.QuasiMeasurePreserving (fun x : ℝ => (x : AddCircle L.val))
      Operators.realLebesgue (Operators.circleLaw L) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Operators.circleLaw, realLebesgue_eq, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  simpa only [zero_add] using
    (isAddFundamentalDomain_Ioc' L.property 0).absolutelyContinuous_map

theorem bridge_coordinate_qmp (β : Paths.Duration) (X Y : ℝ) (t : Paths.Time)
    (h0 : 0 < t.val) (h1 : t.val < 1) :
    Measure.QuasiMeasurePreserving
      (fun ω => X + t.val * (Y-X) + Real.sqrt (2*β.val) * Paths.bridge ω t)
      Paths.noiseLaw Operators.realLebesgue := by
  have ht : 0 < t.val - t.val^2 := by nlinarith
  have hv : Real.toNNReal (t.val - t.val^2) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr ht)
  have hc : Real.sqrt (2*β.val) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (mul_pos (by norm_num) β.property))
  have hg := ProbabilityTheory.gaussianReal_const_add
    (ProbabilityTheory.gaussianReal_const_mul (OAI.HardSphere.Wiener.bridge_eval_law t)
      (Real.sqrt (2*β.val))) (X + t.val*(Y-X))
  rw [← Paths.OAIBridge.bridge_correspondence.1] at hg
  refine ⟨measurable_const.add (measurable_const.mul
    ((ContinuousMap.measurable_eval t).comp Paths.measurable_bridge)), ?_⟩
  rw [Paths.OAIBridge.wiener_correspondence.1, hg.map_eq, realLebesgue_eq]
  apply ProbabilityTheory.gaussianReal_absolutelyContinuous
  exact mul_ne_zero
    (fun h => pow_ne_zero 2 hc (congrArg (fun q : ℝ≥0 => (q : ℝ)) h)) hv

theorem noise_curry_preserving (N : ℕ) :
    MeasurePreserving (fun ω : Paths.Direction N → Paths.Noise => fun i c => ω (i,c))
      (Paths.independentNoise N)
      (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin 3 => Paths.noiseLaw))) := by
  let : IsProbabilityMeasure Paths.noiseLaw := by unfold Paths.noiseLaw; infer_instance
  refine ⟨by fun_prop, ?_⟩
  convert Measure.infinitePi_map_curry (fun (_ : Fin N) (_ : Fin 3) => Paths.noiseLaw) using 1
  · simp only [Measure.infinitePi_eq_pi, Paths.independentNoise, MeasurableEquiv.coe_curry]
    rfl
  · simp only [Measure.infinitePi_eq_pi]

theorem bridge_configuration_qmp (N : ℕ) (L : Paths.Length) (β : Paths.Duration)
    (X Y : Paths.Start N) (t : Paths.Time) (h0 : 0 < t.val) (h1 : t.val < 1) :
    Measure.QuasiMeasurePreserving
      (fun ω => Paths.projectConfiguration N L (Paths.euclideanPaths N β X Y ω t))
      (Paths.independentNoise N) (Operators.torusLaw N L) := by
  let : IsProbabilityMeasure Paths.noiseLaw := by unfold Paths.noiseLaw; infer_instance
  let : IsFiniteMeasure (Operators.circleLaw L) := by rw [circleLaw_eq]; infer_instance
  have hcoord (i : Fin N) (c : Fin 3) :=
    (circle_projection_qmp L).comp (bridge_coordinate_qmp β (X i c) (Y i c) t h0 h1)
  have hi (i : Fin N) := qmp_fin_pi 3 (fun _ => Paths.noiseLaw)
    (fun _ => Operators.circleLaw L) _ (hcoord i)
  have h := (qmp_fin_pi N (fun _ => Measure.pi (fun _ : Fin 3 => Paths.noiseLaw))
    (fun _ => Measure.pi (fun _ : Fin 3 => Operators.circleLaw L)) _ hi).comp
    (noise_curry_preserving N).quasiMeasurePreserving
  exact h

theorem normalized_bridge_eval_qmp (N : ℕ) (L : Paths.Length) (β : Paths.Duration)
    (X Y : Paths.Start N) (t : Paths.Time) (h0 : 0 < t.val) (h1 : t.val < 1) :
    Measure.QuasiMeasurePreserving
      (fun x : Paths.ContainerPath N => Paths.projectConfiguration N L (x t))
      (Paths.normalizedEuclideanBridge N β X Y) (Operators.torusLaw N L) := by
  have hm : Measurable (fun x : Paths.ContainerPath N =>
      Paths.projectConfiguration N L (x t)) := by
    apply Continuous.measurable
    unfold Paths.projectConfiguration Paths.project
    fun_prop
  refine ⟨hm, ?_⟩
  rw [Paths.normalizedEuclideanBridge,
    Measure.map_map hm (Paths.measurable_euclideanPaths N β X Y)]
  exact (bridge_configuration_qmp N L β X Y t h0 h1).absolutelyContinuous

theorem timeLaw_probability : IsProbabilityMeasure Magnetic.timeLaw := by
  constructor
  rw [Magnetic.timeLaw, Measure.map_apply (by unfold Magnetic.clampTime; fun_prop)
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, realLebesgue_eq]
  norm_num

theorem timeLaw_interior : ∀ᵐ t ∂Magnetic.timeLaw, 0 < t.val ∧ t.val < 1 := by
  have h : ∀ᵐ t ∂Operators.realLebesgue.restrict (Icc (0 : ℝ) 1), t ∈ Ioo 0 1 := by
    rw [realLebesgue_eq, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  apply (ae_map_iff (by unfold Magnetic.clampTime; fun_prop)
    (by measurability)).2
  filter_upwards [h] with t ht
  simpa only [Magnetic.clampTime, max_eq_right ht.1.le, min_eq_right ht.2.le,
    Set.mem_Ioo] using ht

theorem bridge_potential_ae {N : ℕ} (L : Paths.Length) (β : Paths.Duration)
    (X Y : Paths.Start N) (V W : Paths.Configuration N L → ℝ)
    (hV : Measurable V) (hW : Measurable W)
    (hVW : V =ᵐ[Operators.torusLaw N L] W) :
    ∀ᵐ x ∂Paths.normalizedEuclideanBridge N β X Y,
      (fun t => V (Paths.projectConfiguration N L (x t))) =ᵐ[Magnetic.timeLaw]
        (fun t => W (Paths.projectConfiguration N L (x t))) := by
  let : IsProbabilityMeasure Magnetic.timeLaw := timeLaw_probability
  let : IsProbabilityMeasure (Paths.normalizedEuclideanBridge N β X Y) :=
    (Paths.OAIBridge.euclidean_endpoint N β X Y).1
  have hm : Measurable (fun z : Paths.ContainerPath N × Paths.Time =>
      Paths.projectConfiguration N L (z.1 z.2)) := by
    apply Continuous.measurable
    unfold Paths.projectConfiguration Paths.project
    fun_prop
  apply (Measure.ae_ae_comm
    (μ := Paths.normalizedEuclideanBridge N β X Y) (ν := Magnetic.timeLaw)
    (p := fun (x : Paths.ContainerPath N) (t : Paths.Time) =>
      V (Paths.projectConfiguration N L (x t)) =
      W (Paths.projectConfiguration N L (x t)))
    (measurableSet_eq_fun (hV.comp hm) (hW.comp hm))).2
  filter_upwards [timeLaw_interior] with t ht
  exact (normalized_bridge_eval_qmp N L β X Y t ht.1 ht.2).ae hVW

end SFLean.Full.W.MGX068
