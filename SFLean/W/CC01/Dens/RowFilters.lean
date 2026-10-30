module

public import SFLean.W.CC01.Dens.SingleAssembly
public import SFLean.W.CC01.Dens.FiniteSplice

@[expose] public section

set_option maxHeartbeats 800000

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Dens
open SFLean.Full.Defs.Paths SFLean.Full.Torus

abbrev cutRows (p : SlabParams) (L : Allocation p) (yz : Cuts p)
    (τ : Equiv.Perm (Row p)) (i : Row p) : Measure (RowPath p) :=
  singleBridge p (cutFrame p L yz) i (τ i)

theorem cutRows_finite (p : SlabParams) (L : Allocation p) (yz : Cuts p)
    (τ : Equiv.Perm (Row p)) (i : Row p) : IsFiniteMeasure (cutRows p L yz τ i) :=
  SFLean.Full.W.LTX020.singleBridge_finite p (cutFrame p L yz) i (τ i)

theorem frozenRow_eq_masked (p : SlabParams) (L : Allocation p)
    (σ τ : Equiv.Perm (Row p)) (ha : agreesOutside p L σ τ) (yz : Cuts p) :
    frozenRow p L σ yz = maskedRows (cutRows p L yz τ) (retained p L)ᶜ
      (fun _ => ContinuousMap.const Time 0) := by
  funext i
  by_cases hi : i ∈ retained p L
  · simp [frozenRow, maskedRows, hi]
  · simp [frozenRow, maskedRows, hi, cutRows, ha i hi]

theorem maskedRows_supported (p : SlabParams) (L : Allocation p) (yz : Cuts p)
    (τ : Equiv.Perm (Row p)) (η : Row p → RowPath p) :
    ∀ᵐ ω ∂Measure.pi (maskedRows (cutRows p L yz τ) (retained p L) η),
      ∀ i ∉ retained p L, ω i = η i := by
  letI := cutRows_finite p L yz τ
  letI := maskedRows_finite (cutRows p L yz τ) (retained p L) η
  apply eventually_all.2
  intro i
  by_cases hi : i ∈ retained p L
  · exact ae_of_all _ fun _ h => (h hi).elim
  · apply (Measure.tendsto_eval_ae_ae
      (μ := maskedRows (cutRows p L yz τ) (retained p L) η) (i := i)).eventually
      (p := fun x : RowPath p => i ∉ retained p L → x = η i)
    simp only [maskedRows, if_neg hi]
    have h : ∀ᵐ x ∂Measure.dirac (η i), x = η i := by simp
    exact h.mono fun x hx _ => hx

theorem pathOf_rowSample (p : SlabParams) (yz : Cuts p)
    (τ : Equiv.Perm (Row p)) (ω : Row p → RowPath p) :
    pathOf p (rowSample p yz τ ω) = ω := by
  funext i
  ext t
  rfl

theorem expose_rowSample_frame (p : SlabParams) (L : Allocation p)
    (σ τ : Equiv.Perm (Row p)) (ha : agreesOutside p L σ τ) (yz : Cuts p)
    (η ω : Row p → RowPath p) (hω : ∀ i ∉ retained p L, ω i = η i)
    (hz : selected p (rowSample p yz τ ω,L)) :
    expose p (rowSample p yz τ ω,L) = frame p L σ yz η := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · funext i
    by_cases hi : i ∈ retained p L
    · have he := SFLean.Full.W.LTX020.retained_eligible p _ hz i hi
      change decide (eligible p (rowSample p yz τ ω) i) = if i ∈ retained p L then true else _
      simp [hi, he]
    · change decide (eligible p (rowSample p yz τ ω) i) = if i ∈ retained p L then _ else _
      rw [if_neg hi]
      apply congrArg (fun q : Prop => decide q)
      apply propext
      simp only [eligible, pathOf_rowSample]
      simp only [rowSample, ← ha i hi, hω i hi]
  · funext i
    change (if i ∈ retained p L then Sum.inl () else Sum.inr (τ i, ω i)) =
      (if i ∈ retained p L then Sum.inl () else Sum.inr (σ i, η i))
    by_cases hi : i ∈ retained p L
    · simp [hi]
    · rw [if_neg hi, if_neg hi, ← ha i hi, hω i hi]

theorem selected_frame_permitted (p : SlabParams) (L : Allocation p)
    (σ τ : Equiv.Perm (Row p)) (yz : Cuts p) (η ω : Row p → RowPath p)
    (hω : ∀ i ∉ retained p L, ω i = η i)
    (hz : selected p (rowSample p yz τ ω,L)) :
    (∀ i ∈ retained p L, ω i ∈ permitted p (frame p L σ yz η) i (τ i)) ∧
      pairCheck p (frame p L σ yz η) ω := by
  have hsurv : ∀ t i k, i ≠ k → r p < torusDistance (side p) (ω i t) (ω k t) :=
    hz.1.1
  constructor
  · intro i hi
    have he := SFLean.Full.W.LTX020.retained_eligible p _ hz i hi
    rw [eligible, pathOf_rowSample] at he
    refine ⟨he.2.2.1, he.2.2.2, ?_⟩
    intro k j ζ hk t
    by_cases hki : k ∈ retained p L
    · simp only [frame, if_pos hki] at hk
      cases hk
    · have heq : (σ k,η k) = (j,ζ) := by
        simpa only [frame, if_neg hki, Sum.inr.injEq] using hk
      have hζ : η k = ζ := congrArg Prod.snd heq
      rw [← hζ, ← hω k hki]
      exact hsurv t i k (fun hik => hki (hik ▸ hi))
  · intro i hi k hk hik _ t
    exact hsurv t i k (ne_of_lt hik)

theorem matching_frame_weighted_test
    (hb : HalfEventsBorelStatement) (hx : ExposureBorelStatement)
    (p : SlabParams) (hs : standing p) (L : Allocation p)
    (σ τ : Equiv.Perm (Row p)) (ha : agreesOutside p L σ τ) (yz : Cuts p)
    (η : Row p → RowPath p) (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z * fiberWeight p L (frame p L σ yz η) z
      ∂matchingMeasure p (frame p L σ yz η) τ) =
      ∫⁻ ω, if selected p (rowSample p yz τ ω,L) then
        f (rowSample p yz τ ω,L) * allocationWeight p (rowSample p yz τ ω) L else 0
        ∂Measure.pi (maskedRows (cutRows p L yz τ) (retained p L) η) := by
  let E := frame p L σ yz η
  let A : Row p → Set (RowPath p) := fun i =>
    if i ∈ retained p L then permitted p E i (τ i) else univ
  have hA (i) : MeasurableSet (A i) := by
    dsimp [A]
    split_ifs
    · exact ((hb p hs).2.2 i (τ i)).preimage measurable_prodMk_left
    · exact MeasurableSet.univ
  have hrow : referenceRow p E τ = fun i =>
      (maskedRows (cutRows p L yz τ) (retained p L) η i).restrict (A i) := by
    funext i
    by_cases hi : i ∈ retained p L
    · simp only [referenceRow, rows, E, frame, if_pos hi, rowKernel, maskedRows,
        A, cutRows, SFLean.Full.Torus.singleBridge, cutFrame]
    · simp only [referenceRow, rows, E, frame, if_neg hi, frozenPath, maskedRows,
        A, Measure.restrict_univ]
  have hpair : Measurable (fun z : Marked p => (E,z)) :=
    measurable_const.prodMk measurable_id
  have hweight : Measurable (fiberWeight p L E) := by
    simpa only [Function.comp_def] using (measurable_fiberWeight hx p hs L).comp hpair
  have hg : Measurable (fun z : Marked p => f z * fiberWeight p L E z) := hf.mul hweight
  have hm : matchesFrozen p E τ := (matchesFrozen_frame_iff p L σ τ yz η).2 ha
  letI := cutRows_finite p L yz τ
  letI := maskedRows_finite (cutRows p L yz τ) (retained p L) η
  rw [SFLean.Full.W.LTX020.lintegral_matchingMeasure p E τ _ hg, if_pos hm, hrow,
    ← Measure.restrict_pi_pi,
    ← lintegral_indicator (SFLean.Full.W.LTX020.pairCheck_measurable p E),
    ← lintegral_indicator (MeasurableSet.univ_pi hA)]
  apply lintegral_congr_ae
  filter_upwards [maskedRows_supported p L yz τ η] with ω hω
  have hrecon : reconstruct p E τ ω = (rowSample p yz τ ω,L) := rfl
  by_cases hz : selected p (rowSample p yz τ ω,L)
  · have hp := selected_frame_permitted p L σ τ yz η ω hω hz
    have haω : ω ∈ univ.pi A := by
      apply mem_univ_pi.2
      intro i
      by_cases hi : i ∈ retained p L
      · simpa only [A, if_pos hi] using hp.1 i hi
      · simp [A,hi]
    have hbω : ω ∈ {ω | pairCheck p E ω} := hp.2
    have he : expose p (rowSample p yz τ ω,L) = E :=
      expose_rowSample_frame p L σ τ ha yz η ω hω hz
    simp only [Set.indicator_of_mem haω, Set.indicator_of_mem hbω, hrecon,
      fiberWeight, hz, he, and_self, if_true]
  · simp [Set.indicator_apply, hrecon, fiberWeight, hz]

end SFLean.Full.W.CC01.Dens
