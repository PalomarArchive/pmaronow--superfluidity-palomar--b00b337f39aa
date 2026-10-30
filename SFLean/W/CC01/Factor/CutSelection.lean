module

public import SFLean.W.CC01.Factor.RowFilters

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Factor
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem cutRows_eq_freeRows (p : Parameters) (L : Allocation p) (yz : Cuts p)
    (τ : Equiv.Perm (Row p)) : Measure.pi (cutRows p L yz τ) = freeRows p yz τ := rfl

theorem freeRows_endpoints (p : Parameters) (yz : Cuts p) (τ : Equiv.Perm (Row p)) :
    ∀ᵐ ω ∂freeRows p yz τ, ∀ i,
      ω i 0 = yz.1 i ∧ ω i 1 = yz.2 (τ i) := by
  have hset : MeasurableSet {ω : Row p → Path | ∀ i,
      ω i 0 = yz.1 i ∧ ω i 1 = yz.2 (τ i)} := by
    simp only [setOf_forall, setOf_and]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply i))
        measurable_const).inter
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval 1).comp (measurable_pi_apply i))
        measurable_const)
  rw [← bridge_freeRows p yz τ]
  apply (ae_map_iff (SFLean.Full.W.LNX038.continuous_rowPaths p.N).measurable.aemeasurable hset).2
  have he : ∀ᵐ ω ∂SFLean.Full.Defs.Paths.euclideanBridge p.N (delta p) yz.1
      (fun i => yz.2 (τ i)), ω 0 = yz.1 ∧ ω 1 = (fun i => yz.2 (τ i)) :=
    Measure.ae_smul_measure
      (SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint p.N (delta p) yz.1
        (fun i => yz.2 (τ i))).2 _
  filter_upwards [he] with ω hω
  intro i
  exact ⟨congrFun hω.1 i, congrFun hω.2 i⟩

theorem allocationWeight_zero_of_not_choices (p : Parameters) (s : SlabSample p)
    (L : Allocation p) (h : ¬ ∀ v, L v ∈ listChoices p s v) : allocationWeight p s L = 0 := by
  obtain ⟨v,hv⟩ := not_forall.mp h
  unfold allocationWeight
  exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

theorem slabComponent_selected_test (p : Parameters) (hΩ : IsOpen p.Ω) (L : Allocation p) (yz : Cuts p)
    (τ : Equiv.Perm (Row p)) (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s, f (s,L) * allocationWeight p s L ∂slabComponent p τ yz) =
      symmetricKernel p (rest p) yz.2 yz.1 *
        ∫⁻ ω, if selected p (rowSample p yz τ ω,L) then
          f (rowSample p yz τ ω,L) * allocationWeight p (rowSample p yz τ ω) L else 0
          ∂Measure.pi (cutRows p L yz τ) := by
  have hg : Measurable (fun s : SlabSample p => f (s,L) * allocationWeight p s L) :=
    (hf.comp (measurable_id.prodMk measurable_const)).mul (measurable_allocationWeight p L)
  have hsurv : MeasurableSet {ω : Row p → Path |
      joinRows p ω ∈ SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω} :=
    (SFLean.Full.W.LNX035.survival_borel p hΩ).preimage
      (SFLean.Full.W.LNX038.continuous_joinRows p).measurable
  rw [lintegral_slabComponent_rows p τ yz _ hg, cutRows_eq_freeRows,
    ← lintegral_indicator hsurv]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [freeRows_endpoints p yz τ] with ω hω
  by_cases hz : selected p (rowSample p yz τ ω,L)
  · have hm : ω ∈ {ω | joinRows p ω ∈ SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω} := hz.1
    simp [Set.indicator_of_mem hm, hz]
  · by_cases hsur : joinRows p ω ∈ SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω
    · have hc : ¬ ∀ v, L v ∈ listChoices p (rowSample p yz τ ω) v := by
        intro hc
        apply hz
        refine ⟨hsur, ?_, hc⟩
        intro i
        change ω i 0 = yz.1 i ∧ ω i 1 = yz.2 (τ i)
        exact hω i
      simp [Set.indicator_apply, hz, allocationWeight_zero_of_not_choices p _ L hc]
    · simp [Set.indicator_apply, hsur, hz]

end SFLean.Full.W.CC01.Factor
