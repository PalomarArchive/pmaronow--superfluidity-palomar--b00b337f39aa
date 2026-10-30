module

public import SFLean.Full.Cycles.ProductNodes
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CYW011

open SFLean.Full.Defs.Paths SFLean.Full.Cycles

attribute [local irreducible] euclideanBridge torusBridge sectorLaw

theorem continuous_projectedPath (N : ℕ) (L : Length) :
    Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

theorem continuous_particlePath (N : ℕ) (L : Length) (i : Fin N) :
    Continuous (fun x : ConfigurationPath N L => particlePath N L x i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ConfigurationPath N L × Time => p.1 p.2 i)
  fun_prop

theorem map_bind {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (K : A → Measure B) (hK : Measurable K)
    (f : B → C) (hf : Measurable f) :
    (μ.bind K).map f = μ.bind (fun a => (K a).map f) := by
  unfold Measure.bind
  rw [← Measure.join_map_map hf, Measure.map_map (Measure.measurable_map f hf) hK]
  rfl

theorem measurable_sectorBridge (hK : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    Measurable (fun X : Start N =>
      euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)) := by
  apply (hK N β).comp (f := fun X : Start N =>
    (X, liftedEndpoint N L (fun i => X (π i)) k))
  unfold liftedEndpoint
  fun_prop

theorem measurable_torusBridge (hK : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) :
    Measurable (fun p : Start N × Start N => torusBridge N L β p.1 p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hp := (continuous_projectedPath N L).measurable
  simp only [torusBridge, Measure.sum_apply _ hs, Measure.map_apply hp hs]
  apply Measurable.tsum
  intro k
  apply (Measure.measurable_coe (hp hs)).comp
  apply (hK N β).comp (f := fun p : Start N × Start N =>
    (p.1, liftedEndpoint N L p.2 k))
  unfold liftedEndpoint
  fun_prop

theorem measurable_permutationBridge (hK : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) :
    Measurable (fun X : Start N => torusBridge N L β X (fun i => X (π i))) := by
  exact (measurable_torusBridge hK N L β).comp
    (f := fun X : Start N => (X, fun i => X (π i))) (by fun_prop)

theorem permutationPathLaw_eq_bind (hK : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) :
    permutationPathLaw N L β π =
      (startLaw N L).bind (fun X => torusBridge N L β X (fun i => X (π i))) := by
  have hp := (continuous_projectedPath N L).measurable
  have hs (k : Sector N) : Measurable (fun X : Start N =>
      (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
        (fun x => (⟨π, π.bijective⟩, projectedPath N L x) : ContainerPath N → Sample N L)) :=
    (Measure.measurable_map _ (measurable_const.prodMk hp)).comp
      (measurable_sectorBridge hK N L β π k)
  ext s hsm
  rw [permutationPathLaw, permutationLaw, Measure.map_apply measurable_snd hsm,
    Measure.sum_apply _ (hsm.preimage measurable_snd),
    Measure.bind_apply hsm (measurable_permutationBridge hK N L β π).aemeasurable]
  simp_rw [sectorLaw, Measure.bind_apply (hsm.preimage measurable_snd) (hs _).aemeasurable,
    Measure.map_apply (measurable_const.prodMk hp) (hsm.preimage measurable_snd)]
  rw [← lintegral_tsum]
  · apply lintegral_congr
    intro X
    simp only [torusBridge, Measure.sum_apply _ hsm, Measure.map_apply hp hsm]
    rfl
  · intro k
    exact ((Measure.measurable_coe (hp hsm)).comp
      (measurable_sectorBridge hK N L β π k)).aemeasurable

theorem project_liftedEndpoint (N : ℕ) (L : Length) (Y : Start N) (k : Sector N) :
    projectConfiguration N L (liftedEndpoint N L Y k) = projectConfiguration N L Y := by
  funext i c
  change ((Y i c + L.val * (k i c : ℝ) : ℝ) : AddCircle L.val) = (Y i c : AddCircle L.val)
  rw [AddCircle.coe_add]
  have hz : ((L.val * (k i c : ℝ) : ℝ) : AddCircle L.val) = 0 :=
    (AddCircle.coe_eq_zero_iff L.val).2 ⟨k i c, by simp [zsmul_eq_mul, mul_comm]⟩
  rw [hz, add_zero]

theorem torusBridge_endpoints (N : ℕ) (L : Length) (β : Duration) (X Y : Start N) :
    ∀ᵐ x ∂torusBridge N L β X Y,
      x zeroTime = projectConfiguration N L X ∧ x oneTime = projectConfiguration N L Y := by
  rw [torusBridge, Measure.ae_sum_iff]
  intro k
  have hp := (continuous_projectedPath N L).measurable
  apply (ae_map_iff hp.aemeasurable ?_).2
  · have he : ∀ᵐ x ∂euclideanBridge N β X (liftedEndpoint N L Y k),
        x zeroTime = X ∧ x oneTime = liftedEndpoint N L Y k := by
      unfold euclideanBridge
      exact Measure.ae_smul_measure (OAIBridge.euclidean_endpoint N β X
        (liftedEndpoint N L Y k)).2 (endpointWeight N β X (liftedEndpoint N L Y k))
    filter_upwards [he] with x hx
    change projectConfiguration N L (x zeroTime) = projectConfiguration N L X ∧
      projectConfiguration N L (x oneTime) = projectConfiguration N L Y
    rw [hx.1, hx.2, project_liftedEndpoint]
    exact ⟨rfl, rfl⟩
  · exact (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)

theorem permutationPathLaw_endpoints (hK : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) :
    ∀ᵐ x ∂permutationPathLaw N L β π, ∀ i, x oneTime i = x zeroTime (π i) := by
  rw [permutationPathLaw_eq_bind hK]
  have hclosed : MeasurableSet
      {x : ConfigurationPath N L | ∀ i, x oneTime i = x zeroTime (π i)} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_eq_fun
      (by fun_prop : Continuous (fun x : ConfigurationPath N L => x oneTime i)).measurable
      (by fun_prop : Continuous (fun x : ConfigurationPath N L => x zeroTime (π i))).measurable
  change ((startLaw N L).bind (fun X => torusBridge N L β X (fun i => X (π i))))
    {x | ∀ i, x oneTime i = x zeroTime (π i)}ᶜ = 0
  rw [Measure.bind_apply hclosed.compl (measurable_permutationBridge hK N L β π).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro X
  apply ae_iff.mp
  filter_upwards [torusBridge_endpoints N L β X (fun i => X (π i))] with x hx i
  rw [hx.1, hx.2]
  rfl

end SFLean.Full.W.CYW011
