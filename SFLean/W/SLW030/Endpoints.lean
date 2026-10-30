module

public import SFLean.Full.Slabs.Foundations

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace SFLean.Full.W.SLW030
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem project_representative (N : ℕ) (L : Length) (Y : Configuration N L) :
    projectConfiguration N L (representative N L Y) = Y := by
  funext i c
  exact (QuotientAddGroup.equivIcoMod L.property 0).symm_apply_apply (Y i c)

theorem project_liftedEndpoint (N : ℕ) (L : Length) (Y : Start N) (k : Sector N) :
    projectConfiguration N L (liftedEndpoint N L Y k) = projectConfiguration N L Y := by
  funext i c
  change ((Y i c + L.val * (k i c : ℝ) : ℝ) : AddCircle L.val) = (Y i c : AddCircle L.val)
  rw [mul_comm L.val, ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

theorem euclidean_endpoints (h : EuclideanEndpointStatement) (N : ℕ) (s : Duration)
    (Y Z : Start N) : ∀ᵐ x ∂euclideanBridge N s Y Z,
      x zeroTime = Y ∧ x oneTime = Z :=
  Measure.ae_smul_measure (h N s Y Z).2 _

theorem torus_endpoints (h : EuclideanEndpointStatement) (N : ℕ) (L : Length)
    (s : Duration) (Y Z : Configuration N L) :
    ∀ᵐ x ∂(torusGas N L 0).bridge s Y Z, x zeroTime = Y ∧ x oneTime = Z := by
  haveI : Fact (0 < L.val) := ⟨L.property⟩
  haveI : BorelSpace (Torus L) := inferInstance
  apply Measure.ae_sum_iff.mpr
  intro k
  have hm : Measurable (projectedPath N L) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
    unfold projectConfiguration project
    fun_prop
  apply (ae_map_iff hm.aemeasurable
    ((measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const))).mpr
  filter_upwards [euclidean_endpoints h N s (representative N L Y)
    (liftedEndpoint N L (representative N L Z) k)] with x hx
  change projectConfiguration N L (x zeroTime) = Y ∧ projectConfiguration N L (x oneTime) = Z
  rw [hx.1, hx.2, project_liftedEndpoint, project_representative, project_representative]
  exact ⟨rfl, rfl⟩

theorem rawSlab_endpoints {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] [SecondCountableTopology X] (G : Gas N X) (s : Duration)
    (h : ∀ Y Z, ∀ᵐ x ∂G.bridge s Y Z, x zeroTime = Y ∧ x oneTime = Z)
    (c : Config N X × Config N X) :
    ∀ᵐ d ∂rawSlab G s c, d.2 zeroTime = c.1 ∧
      d.2 oneTime = fun i => c.2 (d.1.val i) := by
  apply Measure.ae_smul_measure
  apply Measure.ae_sum_iff.mpr
  intro π
  have ht : Measurable (fun d : Slab N X => fun i => c.2 (d.1.val i)) :=
    (measurable_of_countable (fun π : PermCode N => fun i => c.2 (π.val i))).comp measurable_fst
  apply (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable
    ((measurableSet_eq_fun ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd)
      measurable_const).inter
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval oneTime).comp measurable_snd) ht))).mpr
  exact ae_restrict_le (h c.1 (fun i => c.2 (π i)))

end SFLean.Full.W.SLW030
