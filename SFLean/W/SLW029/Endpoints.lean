module

public import SFLean.Full.Slabs.Foundations
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.SLW029
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem project_representative (N : ℕ) (L : Length) (Y : Configuration N L) :
    projectConfiguration N L (representative N L Y) = Y := by
  funext i c
  exact (QuotientAddGroup.equivIcoMod L.property 0).symm_apply_apply (Y i c)

theorem project_liftedEndpoint (N : ℕ) (L : Length) (Y : Start N) (k : Sector N) :
    projectConfiguration N L (liftedEndpoint N L Y k) = projectConfiguration N L Y := by
  funext i c
  change ((Y i c + L.val * (k i c : ℝ) : ℝ) : AddCircle L.val) = _
  simp [mul_comm L.val, projectConfiguration, project]

theorem euclidean_endpoints (N : ℕ) (s : Duration) (Y Z : Start N) :
    ∀ᵐ x ∂euclideanBridge N s Y Z, x zeroTime = Y ∧ x oneTime = Z := by
  exact Measure.ae_smul_measure (OAIBridge.euclidean_endpoint N s Y Z).2 _

theorem torus_endpoints (N : ℕ) (L : Length) (s : Duration) (Y Z : Configuration N L) :
    ∀ᵐ x ∂torusBridge N L s (representative N L Y) (representative N L Z),
      x zeroTime = Y ∧ x oneTime = Z := by
  apply Measure.ae_sum_iff.2
  intro k
  have hm : Measurable (projectedPath N L) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
    unfold projectConfiguration project
    fun_prop
  apply (ae_map_iff hm.aemeasurable
    ((measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const))).2
  filter_upwards [euclidean_endpoints N s (representative N L Y)
    (liftedEndpoint N L (representative N L Z) k)] with x hx
  change projectConfiguration N L (x zeroTime) = Y ∧ projectConfiguration N L (x oneTime) = Z
  rw [hx.1, hx.2, project_liftedEndpoint, project_representative, project_representative]
  exact ⟨rfl, rfl⟩

theorem physical_spatial_sfinite : Physical fun _ _ _ _ G => SFinite G.spatial := by
  constructor
  · intro N L a _
    change SFinite ((startLaw N L).map (projectConfiguration N L))
    unfold startLaw configurationLebesgue euclideanLebesgue
    infer_instance
  · intro N L a Ω x₀ _
    change SFinite (configurationLebesgue N)
    unfold configurationLebesgue euclideanLebesgue
    infer_instance

theorem physical_endpoints : Physical fun _ _ _ _ G =>
    ∀ s Y Z, ∀ᵐ x ∂G.bridge s Y Z, x zeroTime = Y ∧ x oneTime = Z := by
  exact ⟨fun N L a _ => torus_endpoints N L, fun N L a Ω x₀ _ => euclidean_endpoints N⟩

theorem physical_survival : Physical fun _ _ _ _ G =>
    ∀ x ∈ G.survival, ∀ t : Time, x t ∈ G.configurations := by
  exact ⟨fun _ _ _ _ _ hx => hx, fun _ _ _ _ _ _ _ hx => hx⟩

end SFLean.Full.W.SLW029
