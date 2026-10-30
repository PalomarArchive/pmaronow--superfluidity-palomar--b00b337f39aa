module

public import SFLean.W.CC01.Dens.RowFilters

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Dens
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem cutRows_eq_freeRows (p : SlabParams) (L : Allocation p) (yz : Cuts p)
    (τ : Equiv.Perm (Row p)) : Measure.pi (cutRows p L yz τ) = freeRows p yz τ := rfl

theorem freeRows_endpoints (p : SlabParams) (yz : Cuts p) (τ : Equiv.Perm (Row p)) :
    ∀ᵐ ω ∂freeRows p yz τ, ∀ i,
      ω i zeroTime = yz.1 i ∧ ω i oneTime = yz.2 (τ i) := by
  have hset : MeasurableSet {ω : Row p → RowPath p | ∀ i,
      ω i zeroTime = yz.1 i ∧ ω i oneTime = yz.2 (τ i)} := by
    simp only [setOf_forall, setOf_and]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval zeroTime).comp (measurable_pi_apply i))
        measurable_const).inter
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval oneTime).comp (measurable_pi_apply i))
        measurable_const)
  rw [← bridge_freeRows p yz τ]
  apply (ae_map_iff (SFLean.Full.W.LTX020.continuous_torusRows p.N (side p)).measurable.aemeasurable
    hset).2
  filter_upwards [SFLean.Full.W.SLW028.torusBridge_endpoints p.N (side p) (slabDuration p)
    (representative p.N (side p) yz.1)
    (representative p.N (side p) (fun i => yz.2 (τ i)))] with ω hω
  intro i
  simpa only [particlePath, ContinuousMap.coe_mk,
    SFLean.Full.W.SLW028.project_representative] using
    And.intro (congrFun hω.1 i) (congrFun hω.2 i)

theorem allocationWeight_zero_of_not_choices (p : SlabParams) (s : SlabSample p)
    (L : Allocation p) (h : ¬ ∀ v, L v ∈ listChoices p s v) : allocationWeight p s L = 0 := by
  obtain ⟨v,hv⟩ := not_forall.mp h
  unfold allocationWeight
  exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

theorem slabComponent_selected_test (p : SlabParams) (L : Allocation p) (yz : Cuts p)
    (τ : Equiv.Perm (Row p)) (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s, f (s,L) * allocationWeight p s L ∂SFLean.Full.W.F2LTO020.slabComponent p τ yz) =
      symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1 *
        ∫⁻ ω, if selected p (rowSample p yz τ ω,L) then
          f (rowSample p yz τ ω,L) * allocationWeight p (rowSample p yz τ ω) L else 0
          ∂Measure.pi (cutRows p L yz τ) := by
  have hg : Measurable (fun s : SlabSample p => f (s,L) * allocationWeight p s L) :=
    (hf.comp (measurable_id.prodMk measurable_const)).mul (measurable_allocationWeight p L)
  have hsurv : MeasurableSet {ω : Row p → RowPath p |
      joinRows p ω ∈ survives p.N (side p) (r p)} :=
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 p.N (side p) (r p)).2.measurableSet.preimage
      (SFLean.Full.W.LTX020.continuous_joinRows p).measurable
  rw [lintegral_slabComponent_rows p τ yz _ hg, cutRows_eq_freeRows,
    ← lintegral_indicator hsurv]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [freeRows_endpoints p yz τ] with ω hω
  by_cases hz : selected p (rowSample p yz τ ω,L)
  · have hm : ω ∈ {ω | joinRows p ω ∈ survives p.N (side p) (r p)} := hz.1.1
    simp [Set.indicator_of_mem hm, hz]
  · by_cases hsur : joinRows p ω ∈ survives p.N (side p) (r p)
    · have hc : ¬ ∀ v, L v ∈ listChoices p (rowSample p yz τ ω) v := by
        intro hc
        apply hz
        refine ⟨⟨hsur, ?_⟩, hc⟩
        intro i
        change ω i zeroTime = yz.1 i ∧ ω i oneTime = yz.2 (τ i)
        exact hω i
      simp [Set.indicator_apply, hz, allocationWeight_zero_of_not_choices p _ L hc]
    · simp [Set.indicator_apply, hsur, hz]

end SFLean.Full.W.CC01.Dens
