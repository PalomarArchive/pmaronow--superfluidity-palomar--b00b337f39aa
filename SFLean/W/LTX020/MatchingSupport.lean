module

public import SFLean.W.LTX020.BridgeProducts
public import SFLean.W.LTX020.MatchingIntegrals

@[expose] public section

/-! Finiteness and support on attained matching fibers. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX020

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem exposed_singleton_measurable (p : SlabParams) (E : Exposed p) :
    MeasurableSet ({E} : Set (Exposed p)) := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have hcode (i : Row p) : MeasurableSet ({E.2.2.2 i} : Set (Unit ⊕ (Row p × RowPath p))) := by
    cases E.2.2.2 i with
    | inl u => simpa only [image_singleton] using (measurableSet_singleton u).inl_image
    | inr z => simpa only [image_singleton] using (measurableSet_singleton z).inr_image
  have hcodes : MeasurableSet ({E.2.2.2} : Set (Row p → Unit ⊕ (Row p × RowPath p))) := by
    rw [← univ_pi_singleton]
    exact MeasurableSet.univ_pi hcode
  have hcuts : MeasurableSet ({E.1} : Set (Cuts p)) := by
    simpa only [singleton_prod_singleton] using
      (measurableSet_singleton E.1.1).prod (measurableSet_singleton E.1.2)
  simpa only [singleton_prod_singleton] using
    hcuts.prod ((measurableSet_singleton E.2.1).prod
      ((measurableSet_singleton E.2.2.1).prod hcodes))

theorem singleBridge_finite (p : SlabParams) (E : Exposed p) (i j : Row p) :
    IsFiniteMeasure (singleBridge p E i j) :=
  rowTorusBridge_finite (side p) (slabDuration p)
    (representative p.N (side p) E.1.1 i) (representative p.N (side p) E.1.2 j)

theorem referenceRow_finite (p : SlabParams) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) :
    IsFiniteMeasure (referenceRow p E π i) := by
  unfold referenceRow
  split_ifs
  · let := singleBridge_finite p E i (π i)
    unfold rowKernel
    infer_instance
  · infer_instance

theorem matchingMeasure_finite (p : SlabParams) (E : Exposed p)
    (π : Equiv.Perm (Row p)) : IsFiniteMeasure (matchingMeasure p E π) := by
  let := referenceRow_finite p E π
  unfold matchingMeasure
  split_ifs <;> infer_instance

theorem matchingRaw_finite (p : SlabParams) (E : Exposed p) :
    IsFiniteMeasure (matchingRaw p E) := by
  let := matchingMeasure_finite p E
  rw [matchingRaw, Measure.sum_fintype]
  infer_instance

theorem Xi_lt_top (p : SlabParams) (E : Exposed p) : Xi p E < ⊤ := by
  let := matchingRaw_finite p E
  exact measure_lt_top (matchingRaw p E) univ

theorem referenceRows_supported (hb : HalfEventsBorelStatement)
    (p : SlabParams) (hs : standing p) (E : Exposed p) (π : Equiv.Perm (Row p)) :
    ∀ᵐ ω ∂Measure.pi (referenceRow p E π),
      (∀ i ∈ rows p E, ω i ∈ permitted p E i (π i)) ∧
        (∀ i ∉ rows p E, ω i = frozenPath p E i) := by
  let := referenceRow_finite p E π
  have hrow (i : Row p) : ∀ᵐ ω ∂Measure.pi (referenceRow p E π),
      (i ∈ rows p E → ω i ∈ permitted p E i (π i)) ∧
        (i ∉ rows p E → ω i = frozenPath p E i) := by
    apply (Measure.tendsto_eval_ae_ae (μ := referenceRow p E π) (i := i)).eventually
      (p := fun ω : RowPath p =>
        (i ∈ rows p E → ω ∈ permitted p E i (π i)) ∧
          (i ∉ rows p E → ω = frozenPath p E i))
    by_cases hi : i ∈ rows p E
    · have hperm : MeasurableSet (permitted p E i (π i)) :=
        ((hb p hs).2.2 i (π i)).preimage measurable_prodMk_left
      simp only [referenceRow, ite_eq_left hi, rowKernel]
      exact (ae_restrict_mem hperm).mono fun ω hω => ⟨fun _ => hω, fun h => (h hi).elim⟩
    · simp only [referenceRow, ite_eq_right hi]
      have heq : ∀ᵐ ω ∂Measure.dirac (frozenPath p E i), ω = frozenPath p E i := by simp
      exact heq.mono fun ω hω =>
        ⟨fun h => (hi h).elim, fun _ => hω⟩
  exact (eventually_all.2 hrow).mono fun ω hω =>
    ⟨fun i hi => (hω i).1 hi, fun i hi => (hω i).2 hi⟩

theorem matchingMeasure_supported (hb : HalfEventsBorelStatement)
    (hx : ExposureBorelStatement) (hw : AllocationWeightsInvariant)
    (hsurv : SurvivalFactorizationStatement)
    (p : SlabParams) (hs : standing p) (E : Exposed p) (hE : attained p E)
    (π : Equiv.Perm (Row p)) :
    ∀ᵐ z ∂matchingMeasure p E π, selected p z ∧ expose p z = E := by
  obtain ⟨z, hz, rfl⟩ := hE
  unfold matchingMeasure
  split_ifs with hπ
  · have hevent : MeasurableSet {w : Marked p | selected p w ∧ expose p w = expose p z} :=
      (hx p hs).2.inter ((hx p hs).1 (exposed_singleton_measurable p (expose p z)))
    apply (ae_map_iff (measurable_reconstruct p (expose p z) π).aemeasurable hevent).2
    filter_upwards [ae_restrict_of_ae (referenceRows_supported hb p hs (expose p z) π),
      ae_restrict_mem (pairCheck_measurable p (expose p z))] with ω hω hcheck
    exact ⟨(selected_reconstruct_iff hw hsurv p hs z hz π hπ ω hω.1 hω.2).2 hcheck,
      exposure_reconstruct p z hz π hπ ω hω.1 hω.2⟩
  · simp

theorem matchingRaw_supported (hb : HalfEventsBorelStatement)
    (hx : ExposureBorelStatement) (hw : AllocationWeightsInvariant)
    (hsurv : SurvivalFactorizationStatement)
    (p : SlabParams) (hs : standing p) (E : Exposed p) (hE : attained p E) :
    ∀ᵐ z ∂matchingRaw p E, selected p z ∧ expose p z = E := by
  apply Measure.ae_sum_iff.mpr
  intro π
  exact matchingMeasure_supported hb hx hw hsurv p hs E hE π

theorem lintegral_matchingRaw_exposure (hb : HalfEventsBorelStatement)
    (hx : ExposureBorelStatement) (hw : AllocationWeightsInvariant)
    (hsurv : SurvivalFactorizationStatement)
    (p : SlabParams) (hs : standing p) (E : Exposed p) (hE : attained p E)
    (f : Exposed p × Marked p → ℝ≥0∞) :
    (∫⁻ z, f (expose p z, z) ∂matchingRaw p E) = ∫⁻ z, f (E, z) ∂matchingRaw p E := by
  apply lintegral_congr_ae
  filter_upwards [matchingRaw_supported hb hx hw hsurv p hs E hE] with z hz
  rw [hz.2]

theorem slabBridge_rows (p : SlabParams) (E : Exposed p) (π : Equiv.Perm (Row p)) :
    (torusBridge p.N (side p) (slabDuration p)
      (representative p.N (side p) E.1.1)
      (representative p.N (side p) (fun i => E.1.2 (π i)))).map
        (fun ω i => particlePath p.N (side p) ω i) =
      Measure.pi (fun i => singleBridge p E i (π i)) := by
  have hrep : representative p.N (side p) (fun i => E.1.2 (π i)) =
      fun i => representative p.N (side p) E.1.2 (π i) := rfl
  rw [hrep, torus_bridge_rows]
  rfl

end SFLean.Full.W.LTX020
