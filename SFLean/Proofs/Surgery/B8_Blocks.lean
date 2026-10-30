module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-! Lemma 7.8: absorbed block integrals and conditional normalizers. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [MeasurableSpace P]
variable (F : Fiber I J P)

lemma b8_measurable_absorb (hF : FiberLaws F) (O : Finset I) (ω : I → P) (i : I) :
    MeasurableSet {x | ∀ k ∈ O, (x, ω k) ∈ F.ok i k} := by
  have heq : {x | ∀ k ∈ O, (x, ω k) ∈ F.ok i k} =
      ⋂ k ∈ O, (fun x => (x,ω k)) ⁻¹' F.ok i k := by ext x; simp
  rw [heq]
  exact MeasurableSet.biInter (Set.to_countable _) fun k _ =>
    (hF.2.2.2.1 i k).preimage (measurable_id.prodMk measurable_const)

lemma b8_zblock_integral (hF : FiberLaws F) (τ : I ≃ J) (O W X : Finset I) (ω : I → P) :
    F.ZBlock τ O W X ω =
      ∫⁻ y : W → P,
        (Set.univ.pi (fun i : W => {x | ∀ k ∈ O, (x,ω k) ∈ F.ok i k})).indicator
          (fun y => (F.passBlock W X).indicator 1 (updateFinset ω W y)) y
        ∂Measure.pi (fun i : W => F.K i (τ i)) := by
  letI (i : I) : IsFiniteMeasure (F.K i (τ i)) := hF.1 i (τ i)
  unfold Fiber.ZBlock lmarginal Fiber.absorbed
  rw [← Measure.restrict_pi_pi]
  symm
  apply lintegral_indicator
  exact MeasurableSet.univ_pi fun i => b8_measurable_absorb F hF O ω i

lemma b8_zblock_eq_zs (hF : FiberLaws F) (τ : I ≃ J) (O W X : Finset I)
    (hOX : O ∪ X = Wᶜ) (ω : I → P) : F.ZBlock τ O W X ω = F.ZS τ W ω := by
  rw [b8_zblock_integral F hF]
  unfold Fiber.ZS lmarginal
  apply lintegral_congr
  intro y
  have hout {k : I} (hk : k ∉ W) : updateFinset ω W y k = ω k := by
    simp [updateFinset, hk]
  have heq : (∀ i : W, y i ∈ {x | ∀ k ∈ O, (x,ω k) ∈ F.ok i k}) ∧
      updateFinset ω W y ∈ F.passBlock W X ↔ updateFinset ω W y ∈ F.passSet W := by
    constructor
    · rintro ⟨ha, hb⟩ i hi k hki
      by_cases hk : k ∈ W
      · exact hb.1 i hi k hk hki
      · have hkOX : k ∈ O ∪ X := by rw [hOX]; exact mem_compl.2 hk
        rcases mem_union.1 hkOX with hkO | hkX
        · simpa [updateFinset, hi, hk] using ha ⟨i,hi⟩ k hkO
        · exact hb.2 i hi k hkX
    · intro h
      constructor
      · intro i k hk
        have hkW : k ∉ W := by
          have := mem_compl.1 (hOX ▸ mem_union_left X hk)
          exact this
        have hki : k ≠ i := by intro he; exact hkW (he ▸ i.2)
        simpa [updateFinset, i.2, hkW] using h i i.2 k hki
      · constructor
        · intro i hi k _ hki
          exact h i hi k hki
        · intro i hi k hk
          have hkW : k ∉ W := mem_compl.1 (hOX ▸ mem_union_right O hk)
          exact h i hi k (fun he => hkW (he ▸ hi))
  have hr : y ∈ Set.univ.pi (fun i : W => {x | ∀ k ∈ O, (x,ω k) ∈ F.ok i k}) ↔
      ∀ i : W, y i ∈ {x | ∀ k ∈ O, (x,ω k) ∈ F.ok i k} := by simp
  change _ = (F.passSet W).indicator 1 (updateFinset ω W y)
  by_cases ha : ∀ i : W, y i ∈ {x | ∀ k ∈ O, (x,ω k) ∈ F.ok i k}
  · by_cases hb : updateFinset ω W y ∈ F.passBlock W X
    · simp [Set.indicator_of_mem, hr.2 ha, hb, heq.1 ⟨ha,hb⟩]
    · have hn : updateFinset ω W y ∉ F.passSet W := fun h => hb (heq.2 h).2
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hr.2 ha, hb, hn]
  · have hn : updateFinset ω W y ∉ F.passSet W := fun h => ha (heq.2 h).1
    simp [Set.indicator_of_notMem, mt hr.1 ha, hn]

lemma b8_zblock_empty (τ : I ≃ J) (O X : Finset I) (ω : I → P) :
    F.ZBlock τ O ∅ X ω = 1 := by
  simp [Fiber.ZBlock, Fiber.passBlock]

lemma b8_zblock_drop_opponents (τ : I ≃ J) (O W X : Finset I) (ω : I → P)
    (hchecks : ∀ i ∈ W, ∀ k ∈ X, F.ok i k = Set.univ) :
    F.ZBlock τ O W X ω = F.ZBlock τ O W ∅ ω := by
  unfold Fiber.ZBlock
  congr 1
  ext z
  have hsets : z ∈ F.passBlock W X ↔ z ∈ F.passBlock W ∅ := by
    constructor
    · intro h
      exact ⟨h.1, by simp⟩
    · intro h
      exact ⟨h.1, fun i hi k hk => by rw [hchecks i hi k hk]; trivial⟩
  by_cases h : z ∈ F.passBlock W X
  · simp [Set.indicator_of_mem, h, hsets.1 h]
  · simp [Set.indicator_of_notMem, h, mt hsets.2 h]

lemma b8_zblock_lt_top (hF : FiberLaws F) (τ : I ≃ J) (O W X : Finset I) (ω : I → P) :
    F.ZBlock τ O W X ω ≠ ⊤ := by
  letI (i : I) : IsFiniteMeasure (F.K i (τ i)) := hF.1 i (τ i)
  letI (i : I) : IsFiniteMeasure (F.absorbed τ O ω i) := by
    dsimp [Fiber.absorbed]
    infer_instance
  apply ne_of_lt
  change (∫⁻ y : W → P, _ ∂Measure.pi (fun i : W => F.absorbed τ O ω i)) < ⊤
  apply lt_of_le_of_lt (lintegral_mono fun y => Set.indicator_le_self _ _ _) ?_
  change (∫⁻ _ : W → P, (1 : ℝ≥0∞) ∂Measure.pi
    (fun i : W => F.absorbed τ O ω i)) < ⊤
  simp

end SFLean.Surgery
