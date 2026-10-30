module

public import SFLean.Full.Cycles.GeometryNodes
public import SFLean.W.CYW008.EuclideanKernel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.W.CYW008
open SFLean.Full.Cycles SFLean.Full.Defs.Paths

theorem closedEndpoints_measurable (N : ℕ) (L : Length) :
    MeasurableSet {s : Sample N L | closedEndpoints N L s} := by
  apply measurableSet_setOfPred.mpr
  apply measurable_from_prod_countable_right
  intro p
  apply measurableSet_setOfPred.mp
  simp only [closedEndpoints, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_eq_fun
    (by fun_prop : Continuous (fun x : ConfigurationPath N L => x oneTime i)).measurable
    (by fun_prop : Continuous (fun x : ConfigurationPath N L => x zeroTime (p.val i))).measurable

theorem project_add_integer (L : Length) (v : R3) (k : Fin 3 → ℤ) :
    project L (v + L.val • integerVector k) = project L v := by
  ext c
  change ((v c + L.val * (k c : ℝ) : ℝ) : AddCircle L.val) = (v c : AddCircle L.val)
  rw [AddCircle.coe_add]
  have h : L.val * (k c : ℝ) = (k c) • L.val := by simp [zsmul_eq_mul, mul_comm]
  rw [h, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

theorem measurable_projectedPath (N : ℕ) (L : Length) : Measurable (projectedPath N L) := by
  have hp : Continuous (projectedPath N L) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
    unfold projectConfiguration project
    fun_prop
  exact hp.measurable

theorem ae_bind_of_forall {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (f : A → Measure B) (hf : AEMeasurable f μ)
    (p : B → Prop) (hp : MeasurableSet {b | p b})
    (h : ∀ a, ∀ᵐ b ∂f a, p b) : ∀ᵐ b ∂μ.bind f, p b := by
  rw [ae_iff]
  change (μ.bind f) {b | p b}ᶜ = 0
  rw [Measure.bind_apply hp.compl hf]
  exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun a => ae_iff.mp (h a))

theorem sector_closedEndpoints (he : EuclideanEndpointStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    ∀ᵐ s ∂sectorLaw N L β π k, closedEndpoints N L s := by
  let F (x : ContainerPath N) : Sample N L := (⟨π, π.bijective⟩, projectedPath N L x)
  have hF : Measurable F := measurable_const.prodMk (measurable_projectedPath N L)
  have hY : Measurable (fun X : Start N => liftedEndpoint N L (fun i => X (π i)) k) := by
    unfold liftedEndpoint
    fun_prop
  have hXY : Measurable (fun X : Start N =>
      (X, liftedEndpoint N L (fun i => X (π i)) k)) := measurable_id.prodMk hY
  have hK0 : Measurable (fun X : Start N =>
      euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)) :=
    Measurable.comp
      (g := fun p : Start N × Start N => euclideanBridge N β p.1 p.2)
      (f := fun X : Start N => (X, liftedEndpoint N L (fun i => X (π i)) k))
      (measurable_euclideanBridge N β) hXY
  have hK : Measurable (fun X : Start N =>
      (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map F) :=
    (Measure.measurable_map F hF).comp hK0
  apply ae_bind_of_forall (startLaw N L) _ hK.aemeasurable _ (closedEndpoints_measurable N L)
  intro X
  apply (ae_map_iff hF.aemeasurable (closedEndpoints_measurable N L)).mpr
  apply Measure.ae_smul_measure
  filter_upwards [(he N β X (liftedEndpoint N L (fun i => X (π i)) k)).2] with x hx
  intro i
  change project L (x oneTime i) = project L (x zeroTime (π i))
  rw [hx.1, hx.2]
  exact project_add_integer L (X (π i)) (k i)

theorem BoseEndpointsStatement_holds : SFLean.Full.Cycles.BoseEndpointsStatement := by
  intro he N L a β
  apply Measure.ae_smul_measure
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  apply Measure.ae_sum_iff.mpr
  intro π
  apply Measure.ae_sum_iff.mpr
  intro k
  exact sector_closedEndpoints he N L β π k

end SFLean.Full.W.CYW008
