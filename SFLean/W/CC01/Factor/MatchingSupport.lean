module

public import SFLean.W.CC01.Factor.Survival
public import SFLean.W.CC01.Factor.AllocationWeights
public import SFLean.W.LNX039.Matching
public import SFLean.W.LNX038.BridgeProduct
public import SFLean.W.LNX035.Exposure

@[expose] public section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.CC01.Factor
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

attribute [local irreducible] expose pairCheck selected

theorem pairCheck_borel_at (p : Parameters) (E : Exposed p) :
    MeasurableSet {ω | pairCheck p E ω} := by
  exact (SFLean.Full.W.LNX039.measurable_pairCheck p).preimage
    (show Measurable (fun ω : Row p → Path => (E,ω)) from
      measurable_const.prodMk measurable_id)

/-- Each product row obeys its one-row restriction or is its exposed frozen path. -/
theorem referenceRows_supported (p : Parameters) (E : Exposed p) (π : Equiv.Perm (Row p)) :
    ∀ᵐ ω ∂Measure.pi (referenceRow p E π),
      (∀ i ∈ rows p E, ω i ∈ permitted p E i (π i)) ∧
        (∀ i ∉ rows p E, ω i = frozenPath p E i) := by
  letI := SFLean.Full.W.LNX038.referenceRow_finite p E π
  have hrow (i : Row p) : ∀ᵐ ω ∂Measure.pi (referenceRow p E π),
      (i ∈ rows p E → ω i ∈ permitted p E i (π i)) ∧
        (i ∉ rows p E → ω i = frozenPath p E i) := by
    apply (Measure.tendsto_eval_ae_ae (μ := referenceRow p E π) (i := i)).eventually
      (p := fun ω : Path => (i ∈ rows p E → ω ∈ permitted p E i (π i)) ∧
        (i ∉ rows p E → ω = frozenPath p E i))
    by_cases hi : i ∈ rows p E
    · have hperm : MeasurableSet (permitted p E i (π i)) :=
        (SFLean.Full.W.LNX039.measurable_permitted p i (π i)).preimage measurable_prodMk_left
      simp only [referenceRow, ite_eq_left hi, rowKernel]
      exact (ae_restrict_mem hperm).mono fun ω hω => ⟨fun _ => hω, fun h => (h hi).elim⟩
    · simp only [referenceRow, ite_eq_right hi]
      have heq : ∀ᵐ ω ∂Measure.dirac (frozenPath p E i), ω = frozenPath p E i := by simp
      exact heq.mono fun ω hω => ⟨fun h => (hi h).elim, fun _ => hω⟩
  exact (Filter.eventually_all.2 hrow).mono fun ω hω =>
    ⟨fun i hi => (hω i).1 hi, fun i hi => (hω i).2 hi⟩

/-- On attained data, every matching completion is selected and has that exposure. -/
theorem matchingMeasure_supported (p : Parameters) (hs : standing p)
    (E : Exposed p) (hE : attained p E) (π : Equiv.Perm (Row p)) :
    ∀ᵐ z ∂matchingMeasure p E π, selected p z ∧ expose p z = E := by
  obtain ⟨w, hw, rfl⟩ := hE
  unfold matchingMeasure
  split_ifs with hπ
  · have hevent : MeasurableSet {z : Marked p | selected p z ∧ expose p z = expose p w} :=
      (SFLean.Full.W.LNX035.selected_borel p hs.1.1).inter
        ((SFLean.Full.W.LNX041.exposed_graph_measurable p
          (SFLean.Full.W.LNX035.measurable_expose p)).preimage
            (measurable_const.prodMk measurable_id))
    have hrec : Measurable (reconstruct p (expose p w) π) :=
      (SFLean.Full.W.LNX039.measurable_reconstruct p π).comp measurable_prodMk_left
    apply (ae_map_iff hrec.aemeasurable hevent).2
    have hcheck := pairCheck_borel_at p (expose p w)
    filter_upwards [ae_restrict_of_ae (referenceRows_supported p (expose p w) π),
      ae_restrict_mem hcheck] with ω hω hc
    exact ⟨(selected_reconstruct_iff_pairCheck p hs w hw π hπ ω hω.1 hω.2).2 hc,
      SFLean.Full.W.LNX038.expose_reconstruct p w hw π hπ ω
        (by simpa only [SFLean.Full.W.LNX038.rows_expose] using hω.1)
        (by simpa only [SFLean.Full.W.LNX038.rows_expose] using hω.2)⟩
  · simp

theorem matchingRaw_supported (p : Parameters) (hs : standing p)
    (E : Exposed p) (hE : attained p E) :
    ∀ᵐ z ∂matchingRaw p E, selected p z ∧ expose p z = E := by
  apply Measure.ae_sum_iff.mpr
  intro π
  exact matchingMeasure_supported p hs E hE π

/-- The literal allocation atom is constant on each attained matching fiber. -/
theorem matchingRaw_allocationWeight (p : Parameters) (w : Marked p)
    (hw : selected p w) (L : Allocation p) :
    ∀ᵐ z ∂matchingRaw p (expose p w), allocationWeight p z.1 L = allocationWeight p w.1 L := by
  apply Measure.ae_sum_iff.mpr
  intro π
  unfold matchingMeasure
  split_ifs with hπ
  · have he : MeasurableSet {z : Marked p |
        allocationWeight p z.1 L = allocationWeight p w.1 L} :=
      measurableSet_eq_fun ((measurable_allocationWeight p L).comp measurable_fst) measurable_const
    have hrec : Measurable (reconstruct p (expose p w) π) :=
      (SFLean.Full.W.LNX039.measurable_reconstruct p π).comp measurable_prodMk_left
    apply (ae_map_iff hrec.aemeasurable he).2
    filter_upwards [ae_restrict_of_ae (referenceRows_supported p (expose p w) π)] with ω hω
    exact allocationWeight_reconstruct p w hw π hπ ω hω.1 hω.2 L
  · simp

end SFLean.Full.W.CC01.Factor
