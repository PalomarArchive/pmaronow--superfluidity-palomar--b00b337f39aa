module

public import SFLean.Full.Contrib.CC01.Model.Concrete.RawIndices
public import SFLean.Proofs.Surgery.B2Split

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def rowEquiv (p : Parameters) (E : Exposed p) (hE : attained p E) :
    ↥(rowSet p E) ≃ ↥(rows p E) :=
  { toFun := fun i => ⟨i.val, (rowSet_attained p E hE) ▸ i.property⟩
    invFun := fun i => ⟨i.val, (rowSet_attained p E hE).symm ▸ i.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def retainedPaths (p : Parameters) (E : Exposed p) (ω : Row p → Path) :
    ↥(rowSet p E) → Path := fun i => ω i.val

theorem measurable_retainedPaths (p : Parameters) (E : Exposed p) :
    Measurable (retainedPaths p E) := Measurable.of_eval fun i => measurable_pi_apply i.val

theorem retainedPaths_pairCheck (p : Parameters) (E : Exposed p) (hE : attained p E)
    (ω : Row p → Path) :
    retainedPaths p E ω ∈ (localFiber p E).passSet Finset.univ ↔ pairCheck p E ω := by
  have hr := rowSet_attained p E hE
  constructor
  · intro h i hi k hk hik
    let ri : ↥(rowSet p E) := ⟨i, hr ▸ hi⟩
    let rk : ↥(rowSet p E) := ⟨k, hr ▸ hk⟩
    exact h ri (Finset.mem_univ _) rk (fun he =>
      (ne_of_lt hik) (congrArg Subtype.val he).symm)
  · intro h i _ k hki
    have hne : i.val ≠ k.val := fun he => hki (Subtype.ext he).symm
    have hi : i.val ∈ rows p E := hr ▸ i.property
    have hk : k.val ∈ rows p E := hr ▸ k.property
    rcases lt_or_gt_of_ne hne with hik | hki'
    · exact h _ hi _ hk hik
    · exact (SFLean.Full.W.LNX045.pass_swap p E _ _ _ _).2 (h _ hk _ hi hki')

theorem referenceProduct_retainedPaths (p : Parameters) (E : Exposed p) (hE : attained p E)
    (τ : ↥(rowSet p E) ≃ ↥(slotSet p E)) (π : Equiv.Perm (Row p))
    (hπ : ∀ i : ↥(rowSet p E), π i.val = (τ i).val) :
    (Measure.pi (referenceRow p E π)).map (retainedPaths p E) =
      (localFiber p E).pathMeasure τ := by
  let e := rowEquiv p E hE
  letI := SFLean.Full.W.LNX039.finite_referenceRow p E π
  letI := (localFiber_laws p E).1
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_retainedPaths p E) (MeasurableSet.univ_pi hs)]
  let t : Row p → Set Path := fun r =>
    if hr : r ∈ rows p E then s (e.symm ⟨r,hr⟩) else univ
  have hpre : retainedPaths p E ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext ω
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h r
      dsimp only [t]
      split_ifs with hr
      · exact h (e.symm ⟨r,hr⟩)
      · trivial
    · intro h i
      have hh := h i.val
      change ω i.val ∈ (if hr : i.val ∈ rows p E then s (e.symm ⟨i.val,hr⟩) else univ) at hh
      have hi : i.val ∈ rows p E := (rowSet_attained p E hE) ▸ i.property
      rw [dite_eq_left hi] at hh
      exact hh
  rw [hpre, Measure.pi_pi]
  let f : ↥(rows p E) → ℝ≥0∞ := fun r => rowKernel p E r.val (π r.val) (s (e.symm r))
  have hfull : (∏ r, referenceRow p E π r (t r)) =
      ∏ r, if hr : r ∈ rows p E then f ⟨r,hr⟩ else 1 := by
    apply Finset.prod_congr rfl
    intro r _
    by_cases hr : r ∈ rows p E
    · simp only [referenceRow, t, f, ite_eq_left hr, dite_eq_left hr]
    · simp only [referenceRow, t, ite_eq_right hr, dite_eq_right hr, measure_univ]
  rw [hfull, ← Finset.prod_attach_eq_prod_dite]
  change (∏ r : ↥(rows p E), f r) = _
  calc
    _ = ∏ i, f (e i) := (e.prod_comp f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [f]
      rw [Equiv.symm_apply_apply]
      change rowKernel p E i.val (π i.val) (s i) = rowKernel p E i.val (τ i).val (s i)
      rw [hπ i]

theorem matchingProduct_retainedPaths (p : Parameters) (E : Exposed p) (hE : attained p E)
    (τ : ↥(rowSet p E) ≃ ↥(slotSet p E)) (π : Equiv.Perm (Row p))
    (hπ : ∀ i : ↥(rowSet p E), π i.val = (τ i).val) :
    ((Measure.pi (referenceRow p E π)).restrict {ω | pairCheck p E ω}).map
      (retainedPaths p E) = (localFiber p E).M τ := by
  have hpass := SFLean.Surgery.Fiber.measurableSet_passSet (localFiber p E)
    (localFiber_laws p E) Finset.univ
  rw [SFLean.Surgery.Fiber.M, SFLean.Surgery.Fiber.Φ, withDensity_indicator_one hpass,
    ← referenceProduct_retainedPaths p E hE τ π hπ,
    Measure.restrict_map (measurable_retainedPaths p E) hpass]
  congr 2
  ext ω
  exact (retainedPaths_pairCheck p E hE ω).symm

end SFLean.Full.Contrib.CC01.Model.Concrete
