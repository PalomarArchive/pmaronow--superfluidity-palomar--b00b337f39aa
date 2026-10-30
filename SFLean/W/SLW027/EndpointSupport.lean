module

public import SFLean.W.SLW027.Permutations

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW027
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem euclideanBridge_endpoints (N : ℕ) (s : Duration) (Y Z : Start N) :
    ∀ᵐ x ∂euclideanBridge N s Y Z, x zeroTime = Y ∧ x oneTime = Z := by
  exact Measure.ae_smul_measure (OAIBridge.euclidean_endpoint N s Y Z).2
    (endpointWeight N s Y Z)

theorem project_representative (N : ℕ) (L : Length) (Y : Configuration N L) :
    projectConfiguration N L (representative N L Y) = Y := by
  ext i c
  exact (QuotientAddGroup.equivIcoMod L.property 0).left_inv (Y i c)

theorem project_liftedEndpoint (N : ℕ) (L : Length) (Y : Start N) (k : Sector N) :
    projectConfiguration N L (liftedEndpoint N L Y k) = projectConfiguration N L Y := by
  ext i c
  change ((Y i c + L.val * (k i c : ℝ) : ℝ) : AddCircle L.val) = (Y i c : AddCircle L.val)
  rw [AddCircle.coe_add]
  have hz : ((L.val * (k i c : ℝ) : ℝ) : AddCircle L.val) = 0 := by
    rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [hz, add_zero]

theorem torusBridge_endpoints (N : ℕ) (L : Length) (s : Duration)
    (Y Z : Configuration N L) :
    ∀ᵐ x ∂(torusGas N L 1).bridge s Y Z, x zeroTime = Y ∧ x oneTime = Z := by
  change ∀ᵐ x ∂Measure.sum (fun k : Sector N =>
    (euclideanBridge N s (representative N L Y)
      (liftedEndpoint N L (representative N L Z) k)).map (projectedPath N L)), _
  apply Measure.ae_sum_iff.mpr
  intro k
  have hevent : MeasurableSet {x : ConfigurationPath N L | x zeroTime = Y ∧ x oneTime = Z} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)
  apply (ae_map_iff (projectedPath_measurable N L).aemeasurable hevent).mpr
  filter_upwards [euclideanBridge_endpoints N s (representative N L Y)
    (liftedEndpoint N L (representative N L Z) k)] with x hx
  constructor
  · change projectConfiguration N L (x zeroTime) = Y
    rw [hx.1, project_representative]
  · change projectConfiguration N L (x oneTime) = Z
    rw [hx.2, project_liftedEndpoint, project_representative]

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem survivingBridge_eq_zero (G : Gas N X) (s : Duration) (Y Z : Config N X)
    (hends : ∀ᵐ x ∂G.bridge s Y Z, x zeroTime = Y ∧ x oneTime = Z)
    (hsurv : ∀ x ∈ G.survival, ∀ t, x t ∈ G.configurations)
    (hbad : Y ∉ G.configurations ∨ Z ∉ G.configurations) :
    (G.bridge s Y Z).restrict G.survival = 0 := by
  apply Measure.restrict_eq_zero.mpr
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hends] with x hx
  intro hs
  rcases hbad with hY | hZ
  · exact hY (hx.1 ▸ hsurv x hs zeroTime)
  · exact hZ (hx.2 ▸ hsurv x hs oneTime)

theorem container_survivingBridge_zero (L : Length) (a : ℝ) (Ω : Set R3) (x₀ : R3)
    (s : Duration) (Y Z : Start N)
    (hbad : Y ∉ containerAllowed N L a Ω ∨ Z ∉ containerAllowed N L a Ω) :
    ((containerGas N L a Ω x₀).bridge s Y Z).restrict
      (containerGas N L a Ω x₀).survival = 0 :=
  survivingBridge_eq_zero _ s Y Z (euclideanBridge_endpoints N s Y Z)
    (fun _ h => h) hbad

theorem torus_survivingBridge_zero (L : Length) (a : ℝ) (s : Duration)
    (Y Z : Configuration N L) (hbad : Y ∉ allowed N L a ∨ Z ∉ allowed N L a) :
    ((torusGas N L a).bridge s Y Z).restrict (torusGas N L a).survival = 0 :=
  survivingBridge_eq_zero _ s Y Z (torusBridge_endpoints N L s Y Z)
    (fun _ h => h) hbad

end SFLean.Full.W.SLW027
