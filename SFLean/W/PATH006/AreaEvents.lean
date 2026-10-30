module

public import SFLean.W.PATH006.BridgeMarginal

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.PATH006
open SFLean.Full.Defs.Paths

def areaConverges (N : ℕ) (o : R3) (s : ContainerSample N) : Prop :=
  ∀ i, ∃ v, Tendsto (fun m => singleLeftSum m o
    (containerParticlePath N s.2 i)) atTop (𝓝 v)

theorem measurableSet_areaConverges (hB : AreaBorelStatement) (N : ℕ) (o : R3) :
    MeasurableSet {s | areaConverges N o s} := by
  unfold areaConverges
  simp_rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => (hB o).2.preimage
    ((continuous_particle N i).measurable.comp measurable_snd)

theorem measurableSet_containerClosedEndpoints (N : ℕ) :
    MeasurableSet {s | containerClosedEndpoints N s} := by
  unfold containerClosedEndpoints
  simp_rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hright : Measurable (fun s : ContainerSample N => s.2 zeroTime (s.1.val i)) := by
    apply measurable_from_prod_countable_right
    intro π
    exact (measurable_pi_apply (π.val i)).comp (ContinuousMap.measurable_eval zeroTime)
  exact measurableSet_eq_fun
    ((measurable_pi_apply i).comp ((ContinuousMap.measurable_eval oneTime).comp measurable_snd))
    hright

theorem ae_bridge_areaConverges (hB : AreaBorelStatement) (hM : AreaMidpointStatement)
    (hI : AreaIncrementIdentityStatement) (hD : AreaIncrementBoundStatement)
    (hV : AreaConvergenceStatement) (N : ℕ) (β : Duration)
    (X Y : Start N) (o : R3) :
    ∀ᵐ z ∂normalizedEuclideanBridge N β X Y,
      ∀ i, ∃ v, Tendsto (fun m => singleLeftSum m o
        (containerParticlePath N z i)) atTop (𝓝 v) := by
  rw [ae_all_iff]
  intro i
  have hi := (hV hB hM hI hD β (X i) (Y i) o).1
  apply particle_ae N β X Y i
    (fun z => ∃ v, Tendsto (fun m => singleLeftSum m o z) atTop (𝓝 v))
  exact hi.mono fun z hz => ⟨singleArea o z, hz⟩

theorem ae_sector_good (hB : AreaBorelStatement) (hM : AreaMidpointStatement)
    (hI : AreaIncrementIdentityStatement) (hD : AreaIncrementBoundStatement)
    (hV : AreaConvergenceStatement) (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (β : Duration) (π : Equiv.Perm (Fin N)) (o : R3) :
    ∀ᵐ s ∂containerSectorLaw N L a Ω β π,
      containerClosedEndpoints N s ∧ areaConverges N o s := by
  unfold containerSectorLaw
  apply ae_bind_of_ae _ _ (measurable_sector_kernel N β π).aemeasurable
    _ ((measurableSet_containerClosedEndpoints N).inter (measurableSet_areaConverges hB N o))
  apply ae_of_all
  intro X
  apply (ae_map_iff measurable_prodMk_left.aemeasurable
    ((measurableSet_containerClosedEndpoints N).inter
      (measurableSet_areaConverges hB N o))).mpr
  apply Measure.ae_smul_measure
  have he := (OAIBridge.euclidean_endpoint N β X (fun i => X (π i))).2
  have hc := ae_bridge_areaConverges hB hM hI hD hV N β X (fun i => X (π i)) o
  filter_upwards [he, hc] with z hz hconv
  refine ⟨?_, hconv⟩
  intro i
  change z oneTime i = z zeroTime (π i)
  rw [hz.1, hz.2]

theorem ae_container_good (hB : AreaBorelStatement) (hM : AreaMidpointStatement)
    (hI : AreaIncrementIdentityStatement) (hD : AreaIncrementBoundStatement)
    (hV : AreaConvergenceStatement) (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (β : Duration) (o : R3) :
    ∀ᵐ s ∂containerBose N L a Ω β,
      containerClosedEndpoints N s ∧ areaConverges N o s := by
  apply Measure.ae_smul_measure
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  apply Measure.ae_sum_iff.mpr
  intro π
  exact ae_sector_good hB hM hI hD hV N L a Ω β π o

end SFLean.Full.W.PATH006
