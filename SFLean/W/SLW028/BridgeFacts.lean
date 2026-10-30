module

public import SFLean.Full.Slabs.Foundations
public import SFLean.Full.Defs.Paths.OAIBridge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-! Endpoint support and measurable bridge families for the two physical models. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW028
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem measurable_measure_smul {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {c : A → ℝ≥0∞} {K : A → Measure B} (hc : Measurable c) (hK : Measurable K) :
    Measurable (fun a => c a • K a) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  change Measurable (c * fun a => K a E)
  exact hc.mul ((Measure.measurable_coe hE).comp hK)

theorem measurable_measure_sum {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Countable I] {K : I → A → Measure B} (hK : ∀ i, Measurable (K i)) :
    Measurable (fun a => Measure.sum (fun i => K i a)) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp only [Measure.sum_apply _ hE]
  exact Measurable.tsum fun i => (Measure.measurable_coe hE).comp (hK i)

theorem measurable_measure_restrict {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {K : A → Measure B} (hK : Measurable K) {S : Set B} (hS : MeasurableSet S) :
    Measurable (fun a => (K a).restrict S) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simpa only [Measure.restrict_apply hE, Function.comp_def] using
    (Measure.measurable_coe (hE.inter hS)).comp hK

theorem measurable_bind_family {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure B) [SFinite μ] {K : A × B → Measure C}
    (hK : Measurable K) : Measurable (fun a => μ.bind (fun b => K (a,b))) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have h (a : A) : Measurable (fun b : B => K (a,b)) :=
    hK.comp (measurable_const.prodMk measurable_id)
  simp_rw [Measure.bind_apply hE (h _).aemeasurable]
  exact ((Measure.measurable_coe hE).comp hK).lintegral_prod_right'

theorem measurable_euclideanPaths_joint (N : ℕ) (β : Duration) :
    Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      euclideanPaths N β p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro c
  change Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
    p.1.1 i c + t.val * (p.1.2 i c - p.1.1 i c) +
      Real.sqrt (2 * β.val) * bridge (p.2 (i,c)) t)
  apply Measurable.add
  · fun_prop
  · exact measurable_const.mul ((ContinuousMap.measurable_eval t).comp
      (measurable_bridge.comp ((measurable_pi_apply (i,c)).comp measurable_snd)))

theorem measurable_euclideanBridge_family (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => euclideanBridge N β p.1 p.2) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  have hn : Measurable (fun p : Start N × Start N =>
      normalizedEuclideanBridge N β p.1 p.2) := by
    have h := measurable_bind_family (independentNoise N)
      (Measure.measurable_dirac.comp (measurable_euclideanPaths_joint N β))
    simpa only [normalizedEuclideanBridge, Function.comp_def,
      Measure.bind_dirac_eq_map _ (measurable_euclideanPaths N β _ _)] using h
  apply measurable_measure_smul _ hn
  unfold endpointWeight heatDensity
  fun_prop

theorem measurable_representative (N : ℕ) (L : Length) : Measurable (representative N L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro c
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (T := L.val) 0).measurable.comp
    ((measurable_pi_apply c).comp (measurable_pi_apply i)))

theorem project_representative (N : ℕ) (L : Length) (X : Configuration N L) :
    projectConfiguration N L (representative N L X) = X := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  ext i c
  exact AddCircle.coe_equivIco

theorem project_liftedEndpoint (N : ℕ) (L : Length) (Y : Start N) (k : Sector N) :
    projectConfiguration N L (liftedEndpoint N L Y k) = projectConfiguration N L Y := by
  ext i c
  change ((Y i c + L.val * (k i c : ℝ) : ℝ) : AddCircle L.val) = (Y i c : AddCircle L.val)
  have hz : ((L.val * (k i c : ℝ) : ℝ) : AddCircle L.val) = 0 :=
    (AddCircle.coe_eq_zero_iff L.val).mpr ⟨k i c, by simp [zsmul_eq_mul, mul_comm]⟩
  rw [AddCircle.coe_add, hz, add_zero]

theorem measurable_projectedPath (N : ℕ) (L : Length) : Measurable (projectedPath N L) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact (by unfold projectConfiguration project; fun_prop :
    Continuous (projectConfiguration N L)).measurable.comp (ContinuousMap.measurable_eval t)

theorem measurable_torusBridge_family (N : ℕ) (L : Length) (β : Duration) :
    Measurable (fun p : Start N × Start N => torusBridge N L β p.1 p.2) := by
  unfold torusBridge
  have h (k : Sector N) : Measurable (fun p : Start N × Start N =>
      (euclideanBridge N β p.1 (liftedEndpoint N L p.2 k)).map (projectedPath N L)) := by
    have hl : Measurable (fun p : Start N × Start N => (p.1, liftedEndpoint N L p.2 k)) := by
      refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
      exact ((measurable_pi_apply i).comp measurable_snd).add_const _
    have hb : Measurable (fun p : Start N × Start N =>
        euclideanBridge N β p.1 (liftedEndpoint N L p.2 k)) := by
      simpa only [Function.comp_def] using (measurable_euclideanBridge_family N β).comp hl
    simpa only [Function.comp_def] using
      (Measure.measurable_map _ (measurable_projectedPath N L)).comp hb
  exact measurable_measure_sum h

theorem euclideanBridge_endpoints (N : ℕ) (β : Duration) (X Y : Start N) :
    ∀ᵐ x ∂euclideanBridge N β X Y, x zeroTime = X ∧ x oneTime = Y :=
  Measure.ae_smul_measure (OAIBridge.euclidean_endpoint N β X Y).2 _

theorem torusBridge_endpoints (N : ℕ) (L : Length) (β : Duration) (X Y : Start N) :
    ∀ᵐ x ∂torusBridge N L β X Y,
      x zeroTime = projectConfiguration N L X ∧ x oneTime = projectConfiguration N L Y := by
  apply Measure.ae_sum_iff.2
  intro k
  have hE : MeasurableSet {x : ConfigurationPath N L |
      x zeroTime = projectConfiguration N L X ∧ x oneTime = projectConfiguration N L Y} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)
  apply (ae_map_iff (measurable_projectedPath N L).aemeasurable hE).2
  filter_upwards [euclideanBridge_endpoints N β X (liftedEndpoint N L Y k)] with x hx
  change projectConfiguration N L (x zeroTime) = projectConfiguration N L X ∧
    projectConfiguration N L (x oneTime) = projectConfiguration N L Y
  rw [hx.1, hx.2, project_liftedEndpoint]
  exact ⟨rfl, rfl⟩

theorem isOpen_allowed (N : ℕ) (L : Length) (a : ℝ) : IsOpen (allowed N L a) := by
  simp only [allowed, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt continuous_const (by unfold torusDistance; fun_prop)

theorem measurableSet_survives (N : ℕ) (L : Length) (a : ℝ) :
    MeasurableSet (survives N L a) := by
  have h := ContinuousMap.isOpen_setOfPred_range_subset (X := Time) (isOpen_allowed N L a)
  simpa only [survives, range_subset_iff] using h.measurableSet

theorem isOpen_containerAllowed (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) : IsOpen (containerAllowed N L a Ω) := by
  have hd : IsOpen (dilatedContainer Ω L) := isOpenMap_smul₀ L.property.ne' Ω hΩ
  simp only [containerAllowed, ofPred_and, ofPred_forall]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i => hd.preimage (continuous_apply i)
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt continuous_const (by fun_prop)

theorem measurableSet_containerSurvives (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) : MeasurableSet (containerSurvives N L a Ω) := by
  have h := ContinuousMap.isOpen_setOfPred_range_subset (X := Time)
    (isOpen_containerAllowed N L a Ω hΩ)
  simpa only [containerSurvives, range_subset_iff] using h.measurableSet

theorem measurable_kernelMass {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (s : Duration)
    (hb : Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2))
    (hS : MeasurableSet G.survival) : Measurable (kernelMass G s) := by
  unfold kernelMass
  apply (Measure.measurable_coe MeasurableSet.univ).comp
  unfold rawSlab
  apply measurable_measure_smul measurable_const
  apply measurable_measure_sum
  intro π
  have hp : Measurable (fun c : Config N X × Config N X => (c.1, fun i => c.2 (π i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (π i)).comp measurable_snd)
  have hb' : Measurable (fun c : Config N X × Config N X =>
      G.bridge s c.1 (fun i => c.2 (π i))) := by
    simpa only [Function.comp_def] using hb.comp hp
  simpa only [Function.comp_def] using
    (Measure.measurable_map (fun x : SlabPath N X =>
      ((⟨π, π.bijective⟩ : PermCode N), x))
        (measurable_const.prodMk measurable_id)).comp (measurable_measure_restrict hb' hS)

theorem torusGas_bridge_family (N : ℕ) (L : Length) (a : ℝ) (s : Duration) :
    Measurable (fun c : Configuration N L × Configuration N L =>
      (torusGas N L a).bridge s c.1 c.2) := by
  simpa only [torusGas, Function.comp_def] using
    (measurable_torusBridge_family N L s).comp
      (((measurable_representative N L).comp measurable_fst).prodMk
        ((measurable_representative N L).comp measurable_snd))

theorem torusGas_endpoints (N : ℕ) (L : Length) (a : ℝ) (s : Duration)
    (Y Z : Configuration N L) :
    ∀ᵐ x ∂(torusGas N L a).bridge s Y Z, x zeroTime = Y ∧ x oneTime = Z := by
  simpa only [torusGas, project_representative] using
    torusBridge_endpoints N L s (representative N L Y) (representative N L Z)

theorem sFinite_configurationLebesgue (N : ℕ) : SFinite (configurationLebesgue N) := by
  unfold configurationLebesgue euclideanLebesgue
  infer_instance

theorem sFinite_torusLebesgue (N : ℕ) (L : Length) : SFinite (torusLebesgue N L) := by
  let : SFinite (configurationLebesgue N) := sFinite_configurationLebesgue N
  unfold torusLebesgue startLaw
  infer_instance

end SFLean.Full.W.SLW028
