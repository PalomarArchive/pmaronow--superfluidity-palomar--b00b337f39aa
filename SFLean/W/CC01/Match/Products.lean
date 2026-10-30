module

public import SFLean.W.CC01.Match.Coordinates
public import SFLean.W.LTX021.Matching
public import SFLean.Proofs.Surgery.B2Split

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Match
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR
open SFLean.Full.W.F2LTO026 (rowEquiv slotEquiv row_kernel row_checks)

/-- Read the retained path coordinates in the generic row order. -/
def retainedPaths {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (ha : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (ω : Row p → RowPath p) : A.seed.I (A.expEquiv E) → A.seed.Path :=
  fun i => A.pathEquiv (ω (rowEquiv ha E hE i).val)

theorem measurable_retainedPaths {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (ha : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E) :
    Measurable (retainedPaths ha E hE) :=
  measurable_pi_iff.mpr fun i => ha.2.2.2.2.1.comp (measurable_pi_apply (rowEquiv ha E hE i).val)

theorem retainedPaths_pairCheck {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (ha : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (ω : Row p → RowPath p) :
    retainedPaths ha E hE ω ∈ (A.seed.fiber (A.expEquiv E)).passSet Finset.univ ↔
      pairCheck p E ω := by
  constructor
  · intro h i hi k hk hik
    let ri := (rowEquiv ha E hE).symm ⟨i, hi⟩
    let rk := (rowEquiv ha E hE).symm ⟨k, hk⟩
    have hne : rk ≠ ri := by
      intro he
      have hki : k = i := congrArg Subtype.val
        ((rowEquiv ha E hE).apply_symm_apply ⟨k, hk⟩ |>.symm.trans
          ((congrArg (rowEquiv ha E hE) he).trans
            ((rowEquiv ha E hE).apply_symm_apply ⟨i, hi⟩)))
      exact (ne_of_lt hik) hki.symm
    have hh := (row_checks ha E hE ri rk
      (ω (rowEquiv ha E hE ri).val) (ω (rowEquiv ha E hE rk).val)).1
        (h ri (Finset.mem_univ _) rk hne)
    simpa only [ri, rk, Equiv.apply_symm_apply] using hh
  · intro h i _ k hki
    apply (row_checks ha E hE i k _ _).2
    have hne : (rowEquiv ha E hE i).val ≠ (rowEquiv ha E hE k).val := by
      intro he
      exact hki ((rowEquiv ha E hE).injective (Subtype.ext he)).symm
    rcases lt_or_gt_of_ne hne with hik | hki'
    · exact h _ (rowEquiv ha E hE i).property _ (rowEquiv ha E hE k).property hik
    · exact (SFLean.Full.W.F2LTO025.pass_symmetric p E _ _ _ _).2
        (h _ (rowEquiv ha E hE k).property _ (rowEquiv ha E hE i).property hki')

/-- Projection removes only frozen coordinates, each with Dirac mass one. -/
theorem referenceProduct_retainedPaths {c : Choices} {p : SlabParams}
    {A : SurgeryAdapter p} (ha : EncodingAgreementV2 c p A)
    (hp : standing p) (E : Exposed p) (hE : attained p E)
    (τ : A.seed.I (A.expEquiv E) ≃ A.seed.J (A.expEquiv E))
    (π : Equiv.Perm (Row p))
    (hπ : ∀ i, π (rowEquiv ha E hE i).val = (slotEquiv ha E hE (τ i)).val) :
    (Measure.pi (referenceRow p E π)).map (retainedPaths ha E hE) =
      (A.seed.fiber (A.expEquiv E)).pathMeasure τ := by
  let e : A.seed.I (A.expEquiv E) ≃ ↥(rows p E) := rowEquiv ha E hE
  let := SFLean.Full.W.LTX021.referenceRow_finite p hp E π
  let := (SFLean.Full.W.F2LTO025.fiber_laws_at_attained c p A ha E hE).1
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_retainedPaths ha E hE) (MeasurableSet.univ_pi hs)]
  let t : Row p → Set (RowPath p) := fun r =>
    if hr : r ∈ rows p E then A.pathEquiv ⁻¹' s (e.symm ⟨r, hr⟩) else univ
  have hpre : retainedPaths ha E hE ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext ω
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h r
      dsimp only [t]
      split_ifs with hr
      · have hh := h (e.symm ⟨r, hr⟩)
        change A.pathEquiv (ω (e (e.symm ⟨r, hr⟩)).val) ∈ s (e.symm ⟨r, hr⟩) at hh
        simpa only [Equiv.apply_symm_apply, mem_preimage] using hh
      · trivial
    · intro h i
      have hh := h (e i).val
      change ω (e i).val ∈ (if hr : (e i).val ∈ rows p E then
        A.pathEquiv ⁻¹' s (e.symm ⟨(e i).val, hr⟩) else univ) at hh
      rw [dite_eq_left (e i).property] at hh
      change A.pathEquiv (ω (e i).val) ∈ s (e.symm (e i)) at hh
      rw [Equiv.symm_apply_apply] at hh
      exact hh
  rw [hpre, Measure.pi_pi]
  let f : ↥(rows p E) → ℝ≥0∞ := fun r =>
    rowKernel p E r.val (π r.val) (A.pathEquiv ⁻¹' s (e.symm r))
  have hfull : (∏ r, referenceRow p E π r (t r)) =
      ∏ r, if hr : r ∈ rows p E then f ⟨r, hr⟩ else 1 := by
    apply Finset.prod_congr rfl
    intro r _
    by_cases hr : r ∈ rows p E
    · simp only [referenceRow, t, f, ite_eq_left hr, dite_eq_left hr]
    · simp only [referenceRow, t, ite_eq_right hr, dite_eq_right hr, measure_univ]
  rw [hfull, ← Finset.prod_attach_eq_prod_dite]
  change (∏ r : ↥(rows p E), f r) = _
  calc
    (∏ r : ↥(rows p E), f r) = ∏ i, f (e i) := (e.prod_comp f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [f]
      have hpi : π (e i).val = (slotEquiv ha E hE (τ i)).val := hπ i
      rw [Equiv.symm_apply_apply, hpi]
      have hk : (A.seed.fiber (A.expEquiv E)).K i (τ i) =
          (rowKernel p E (e i).val (slotEquiv ha E hE (τ i)).val).map A.pathEquiv :=
        row_kernel ha E hE i (τ i)
      rw [hk, Measure.map_apply ha.2.2.2.2.1 (hs i)]

/-- The interacting path measure is the same projected restricted product. -/
theorem matchingProduct_retainedPaths {c : Choices} {p : SlabParams}
    {A : SurgeryAdapter p} (ha : EncodingAgreementV2 c p A)
    (hp : standing p) (E : Exposed p) (hE : attained p E)
    (τ : A.seed.I (A.expEquiv E) ≃ A.seed.J (A.expEquiv E))
    (π : Equiv.Perm (Row p))
    (hπ : ∀ i, π (rowEquiv ha E hE i).val = (slotEquiv ha E hE (τ i)).val) :
    ((Measure.pi (referenceRow p E π)).restrict {ω | pairCheck p E ω}).map
        (retainedPaths ha E hE) = (A.seed.fiber (A.expEquiv E)).M τ := by
  have hF := SFLean.Full.W.F2LTO025.fiber_laws_at_attained c p A ha E hE
  have hpass := SFLean.Surgery.Fiber.measurableSet_passSet (A.seed.fiber (A.expEquiv E))
    hF Finset.univ
  rw [SFLean.Surgery.Fiber.M, SFLean.Surgery.Fiber.Φ,
    withDensity_indicator_one hpass,
    ← referenceProduct_retainedPaths ha hp E hE τ π hπ,
    Measure.restrict_map (measurable_retainedPaths ha E hE) hpass]
  congr 2
  ext ω
  exact (retainedPaths_pairCheck ha E hE ω).symm

end SFLean.Full.W.CC01.Match
