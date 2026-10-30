module

public import SFLean.W.FRONT07S.SelectedEvaluation
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace SFLean.Full.W.FRONT201S

open SFLean.Full.Thermal.Energy

/-- Countable ranges give joint evaluation for any measurable parameter space. -/
theorem countable_evaluation_measurable
    {α : Type*} [MeasurableSpace α] {g : Geometry} {j : ℕ}
    (f : α → Scalar g j) (hf : StronglyMeasurable f)
    (hr : (Set.range f).Countable) :
    Measurable (fun p : α × Config j => f p.1 p.2) := by
  classical
  let : MeasurableSpace (Scalar g j) := borel _
  let : BorelSpace (Scalar g j) := ⟨rfl⟩
  let : Countable (Set.range f) := hr.to_subtype
  intro s hs
  have he : (fun p : α × Config j => f p.1 p.2) ⁻¹' s =
      ⋃ u : Set.range f, {p | f p.1 = u.1} ∩ {p | u.1 p.2 ∈ s} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hp
      exact ⟨⟨f p.1, ⟨p.1, rfl⟩⟩, rfl, hp⟩
    · rintro ⟨u, hu, hp⟩
      simpa [hu] using hp
  rw [he]
  apply MeasurableSet.iUnion
  intro u
  exact ((hf.measurable.comp measurable_fst) (measurableSet_singleton u.1)).inter
    (((Lp.stronglyMeasurable u.1).measurable.comp measurable_snd) hs)

/-- The parameter space need not be a configuration space. -/
theorem joint_representative
    {α : Type*} [MeasurableSpace α] {g : Geometry} {j : ℕ}
    (f : α → Scalar g j) (hf : StronglyMeasurable f) :
    ∃ R : α × Config j → ℂ, Measurable R ∧
      ∀ Z, f Z =ᵐ[configLaw g j] fun X => R (Z, X) := by
  obtain ⟨u, hum, hu⟩ := SFLean.Full.W.FRONT07S.exists_fast_countable_approx hf
  let R : α × Config j → ℂ := fun p =>
    u 0 p.1 p.2 + ∑' n, (u (n + 1) p.1 p.2 - u n p.1 p.2)
  have hm (n : ℕ) : Measurable (fun p : α × Config j => u n p.1 p.2) :=
    countable_evaluation_measurable (u n) (hum n).1 (hum n).2
  refine ⟨R, (hm 0).add (Measurable.tsum fun n => (hm (n + 1)).sub (hm n)), ?_⟩
  intro Z
  have hs := SFLean.Full.W.FRONT07S.summable_norm_increments
    (fun n => u n Z) (f Z) (fun n => hu n Z)
  have hfin : (∑' n, ‖u (n + 1) Z - u n Z‖ₑ) ≠ ⊤ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr hs
  have heq := SFLean.Full.W.FRONT07S.tsum_increments
    (fun n => u n Z) (f Z) (fun n => hu n Z)
  filter_upwards [Lp.coeFn_tsum hfin,
    ae_all_iff.2 (fun n => Lp.coeFn_sub (u (n + 1) Z) (u n Z)),
    Lp.coeFn_sub (f Z) (u 0 Z)] with X hX hterms hsub
  rw [heq, hsub] at hX
  have he := hX.trans (tsum_congr hterms)
  exact (sub_eq_iff_eq_add.1 he).trans (add_comm _ _)

/-- One Borel representative works simultaneously for every scalar L2 class. -/
theorem exists_borel_representative (g : Geometry) (j : ℕ) :
    ∃ R : Scalar g j × Config j → ℂ,
      @Measurable _ _ ((borel (Scalar g j)).prod inferInstance) _ R ∧
      ∀ u : Scalar g j, u =ᵐ[configLaw g j] fun X => R (u, X) := by
  let : SigmaFinite (configLaw g j) := SFLean.Full.W.THW008.configLaw_sigmaFinite g j
  let : MeasurableSpace (Scalar g j) := borel _
  let : BorelSpace (Scalar g j) := ⟨rfl⟩
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact joint_representative (id : Scalar g j → Scalar g j) stronglyMeasurable_id

end SFLean.Full.W.FRONT201S
