module

public import SFLean.Full.Defs.Paths.BridgeNodes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH013
open SFLean.Full.Defs.Paths

theorem displacement_of_lift (hex : LiftExistsStatement)
    (hunique : LiftDisplacementUniqueStatement) (L : Length)
    (x : C(Time, Torus L)) (z : C(Time, R3)) (hz : isLift L x z) :
    displacement L x = z oneTime - z zeroTime := by
  exact hunique L x (liftedPath L x) z (Classical.epsilon_spec (hex L x)) hz

theorem measurable_displacement (hex : LiftExistsStatement)
    (hunique : LiftDisplacementUniqueStatement) (L : Length) :
    Measurable (displacement L) := by
  let q : C(Time, R3) → C(Time, Torus L) := fun z =>
    ⟨fun t => project L (z t), by unfold project; fun_prop⟩
  have hq : Measurable q := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : C(Time, R3) × Time => project L (p.1 p.2))
    unfold project
    fun_prop
  have hsurj : Function.Surjective q := by
    intro x
    obtain ⟨z, hz⟩ := hex L x
    exact ⟨z, by ext t c; exact hz t c⟩
  apply (hq.measurable_comp_iff_of_surjective hsurj).mp
  have he : displacement L ∘ q = fun z : C(Time, R3) => z oneTime - z zeroTime := by
    funext z
    exact displacement_of_lift hex hunique L (q z) z (fun _ _ => rfl)
  rw [he]
  exact (by fun_prop : Continuous (fun z : C(Time, R3) =>
    z oneTime - z zeroTime)).measurable

theorem measurable_winding (hex : LiftExistsStatement)
    (hunique : LiftDisplacementUniqueStatement) (N : ℕ) (L : Length) :
    Measurable (winding N L) := by
  unfold winding
  refine Measurable.const_smul ?_ L.val⁻¹
  apply Finset.measurable_sum
  intro i _
  apply (measurable_displacement hex hunique L).comp
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Sample N L × Time => p.1.2 p.2 i)
  fun_prop

theorem winding_projected_of_endpoints (hex : LiftExistsStatement)
    (hunique : LiftDisplacementUniqueStatement) (N : ℕ) (L : Length)
    (π : Equiv.Perm (Fin N)) (k : Sector N) (X : Start N) (x : ContainerPath N)
    (hzero : x zeroTime = X)
    (hone : x oneTime = liftedEndpoint N L (fun i => X (π i)) k) :
    winding N L (⟨π, π.bijective⟩, projectedPath N L x) = ∑ i, integerVector (k i) := by
  have hd (i : Fin N) :
      displacement L (particlePath N L (projectedPath N L x) i) =
        x oneTime i - x zeroTime i :=
    displacement_of_lift hex hunique L _ (containerParticlePath N x i) (fun _ _ => rfl)
  simp only [winding, hd, hzero, hone, liftedEndpoint]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp π]
  rw [add_sub_cancel_left, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ L.property.ne',
    one_smul]

theorem measurable_projectedPath (N : ℕ) (L : Length) :
    Measurable (projectedPath N L) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

theorem measurable_normalizedEuclideanBridge (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => normalizedEuclideanBridge N β p.1 p.2) := by
  let F : (Start N × Start N) × (Direction N → Noise) → ContainerPath N :=
    fun p => euclideanPaths N β p.1.1 p.1.2 p.2
  have hF : Measurable F := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    apply Measurable.of_eval
    intro i
    apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
    apply Measurable.of_eval
    intro c
    change Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
      p.1.1 i c + t.val * (p.1.2 i c - p.1.1 i c) +
        Real.sqrt (2 * β.val) * bridge (p.2 (i, c)) t)
    have hb : Measurable (fun p : (Start N × Start N) × (Direction N → Noise) =>
        bridge (p.2 (i, c)) t) :=
      (ContinuousMap.measurable_eval t).comp
        (measurable_bridge.comp ((measurable_pi_apply (i, c)).comp measurable_snd))
    exact ((by fun_prop : Measurable (fun p : (Start N × Start N) ×
      (Direction N → Noise) => p.1.1 i c + t.val * (p.1.2 i c - p.1.1 i c)))).add
        (hb.const_mul _)
  let : IsProbabilityMeasure (independentNoise N) := by
    unfold independentNoise noiseLaw
    infer_instance
  have hm := (Measure.measurable_map F hF).comp
    (Measurable.map_prodMk_left (ν := independentNoise N) (α := Start N × Start N))
  simpa only [Measure.map_map hF measurable_prodMk_left, Function.comp_def,
    F, normalizedEuclideanBridge] using hm

theorem measurable_euclideanBridge (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × Start N => euclideanBridge N β p.1 p.2) := by
  have hw : Measurable (fun p : Start N × Start N => endpointWeight N β p.1 p.2) := by
    unfold endpointWeight heatDensity
    fun_prop
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [euclideanBridge, Measure.smul_apply, smul_eq_mul]
  exact hw.mul ((Measure.measurable_coe hs).comp (measurable_normalizedEuclideanBridge N β))

theorem WindingSectorStatement_holds : SFLean.Full.Defs.Paths.WindingSectorStatement := by
  intro hex hunique hend N L β π k
  let f : ContainerPath N → Sample N L :=
    fun x => (⟨π, π.bijective⟩, projectedPath N L x)
  have hf : Measurable f := measurable_const.prodMk (measurable_projectedPath N L)
  have hkernel : Measurable (fun X : Start N =>
      (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map f) := by
    have he : Measurable (fun X : Start N =>
        (X, liftedEndpoint N L (fun i => X (π i)) k)) :=
      (by unfold liftedEndpoint; fun_prop : Continuous (fun X : Start N =>
        (X, liftedEndpoint N L (fun i => X (π i)) k))).measurable
    have hb := (measurable_euclideanBridge N β).comp he
    have hm := (Measure.measurable_map f hf).comp hb
    exact hm
  have hp : MeasurableSet {s : Sample N L | winding N L s = ∑ i, integerVector (k i)} :=
    measurableSet_eq_fun (measurable_winding hex hunique N L) measurable_const
  change ((startLaw N L).bind (fun X : Start N =>
    (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map f))
      {s : Sample N L | winding N L s = ∑ i, integerVector (k i)}ᶜ = 0
  rw [Measure.bind_apply hp.compl hkernel.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Eventually.of_forall
  intro X
  change ∀ᵐ s ∂(euclideanBridge N β X
    (liftedEndpoint N L (fun i => X (π i)) k)).map f,
      winding N L s = ∑ i, integerVector (k i)
  apply (ae_map_iff hf.aemeasurable hp).mpr
  unfold euclideanBridge
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [(hend N β X (liftedEndpoint N L (fun i => X (π i)) k)).2] with x hx
  exact winding_projected_of_endpoints hex hunique N L π k X x hx.1 hx.2

theorem integerVector_sum (N : ℕ) (k : Sector N) :
    (∑ i, integerVector (k i)) = integerVector (fun c => ∑ i, k i c) := by
  ext c
  simp [integerVector]

theorem WindingIntegerStatement_holds : SFLean.Full.Defs.Paths.WindingIntegerStatement := by
  intro hsector hex hunique hend N L a β
  unfold bose rawBose
  refine Measure.ae_smul_measure ?_ _
  refine Measure.ae_smul_measure ?_ _
  apply ae_restrict_of_ae
  apply Measure.ae_sum_iff.mpr
  intro π
  apply Measure.ae_sum_iff.mpr
  intro k
  filter_upwards [hsector hex hunique hend N L β π k] with s hs
  exact ⟨fun c => ∑ i, k i c, hs.trans (integerVector_sum N k)⟩

end SFLean.Full.W.PATH013
