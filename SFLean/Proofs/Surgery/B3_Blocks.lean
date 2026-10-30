module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-! Check decomposition and supported marginals for the one-row insertion proof. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B3
variable {I J P : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace P]

/-- The checks imposed on a single row by a finite opponent set. -/
def rowChecks (F : Fiber I J P) (i : I) (T : Finset I) (ω : I → P) : Set P :=
  {x | ∀ k ∈ T, (x, ω k) ∈ F.ok i k}

theorem measurableSet_rowChecks (F : Fiber I J P) (hF : FiberLaws F)
    (i : I) (T : Finset I) (ω : I → P) : MeasurableSet (rowChecks F i T ω) := by
  have heq : rowChecks F i T ω = ⋂ k ∈ T, (fun x : P => (x, ω k)) ⁻¹' F.ok i k := by
    ext x; simp [rowChecks]
  rw [heq]
  exact MeasurableSet.biInter (Set.to_countable (↑T : Set I)) fun k _ =>
    (measurable_id.prodMk measurable_const) (hF.2.2.2.1 i k)

theorem measurable_passBlock (F : Fiber I J P) (hF : FiberLaws F)
    (W X : Finset I) : Measurable ((F.passBlock W X).indicator (1 : (I → P) → ℝ≥0∞)) := by
  have heq : F.passBlock W X =
      (⋂ i ∈ W, ⋂ k ∈ W, ⋂ (_ : k ≠ i),
        (fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k) ∩
      (⋂ i ∈ W, ⋂ k ∈ X, (fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k) := by
    ext ω; simp [Fiber.passBlock]
  apply measurable_one.indicator
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.biInter (Set.to_countable (↑W : Set I)) fun i _ => ?_
    refine MeasurableSet.biInter (Set.to_countable (↑W : Set I)) fun k _ => ?_
    exact MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF.2.2.2.1 i k)
  · refine MeasurableSet.biInter (Set.to_countable (↑W : Set I)) fun i _ => ?_
    exact MeasurableSet.biInter (Set.to_countable (↑X : Set I)) fun k _ =>
      ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF.2.2.2.1 i k)

theorem zhat_eq (F : Fiber I J P) (τ : I ≃ J) (O : Finset I) (ω : I → P) (i : I) :
    F.zhat τ O ω i = F.K i (τ i) (rowChecks F i O ω) := by
  exact Measure.restrict_apply_univ _

theorem zhat_le (F : Fiber I J P) (τ : I ≃ J) (O : Finset I) (ω : I → P) (i : I) :
    F.zhat τ O ω i ≤ F.K i (τ i) Set.univ := by
  rw [zhat_eq]
  exact measure_mono (Set.subset_univ _)

theorem absorbed_null (F : Fiber I J P) (hF : FiberLaws F)
    (τ : I ≃ J) (O : Finset I) (ω : I → P) (i : I) :
    F.absorbed τ O ω i (F.permitted i (τ i))ᶜ = 0 := by
  have hle : F.absorbed τ O ω i (F.permitted i (τ i))ᶜ ≤ 0 :=
    (Measure.restrict_apply_le _ _).trans_eq (hF.2.2.1 i (τ i))
  exact le_antisymm hle bot_le

theorem passBlock_update_iff (F : Fiber I J P) (hF : FiberLaws F)
    {S X : Finset I} {i : I} (hiS : i ∉ S) (hiX : i ∉ X) (z : I → P) (x : P) :
    update z i x ∈ F.passBlock (insert i S) X ↔
      z ∈ F.passBlock S X ∧ x ∈ rowChecks F i (S ∪ X) z := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j hj k hk hkj
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hiS
      have hki : k ≠ i := ne_of_mem_of_not_mem hk hiS
      simpa [hji, hki] using h.1 j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hkj
    · intro j hj k hk
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hiS
      have hki : k ≠ i := ne_of_mem_of_not_mem hk hiX
      simpa [hji, hki] using h.2 j (mem_insert_of_mem hj) k hk
    · intro k hk
      rcases mem_union.mp hk with hk | hk
      · have hki : k ≠ i := ne_of_mem_of_not_mem hk hiS
        simpa [hki] using h.1 i (mem_insert_self _ _) k (mem_insert_of_mem hk) hki
      · have hki : k ≠ i := ne_of_mem_of_not_mem hk hiX
        simpa [hki] using h.2 i (mem_insert_self _ _) k hk
  · rintro ⟨h, hr⟩
    constructor
    · intro j hj k hk hkj
      rcases mem_insert.mp hj with hji | hj
      · subst j
        have hkS : k ∈ S := (mem_insert.mp hk).resolve_left hkj
        simpa [hkj] using hr k (mem_union_left X hkS)
      · have hji : j ≠ i := ne_of_mem_of_not_mem hj hiS
        rcases mem_insert.mp hk with hki | hk
        · subst k
          have hh := (hF.2.2.2.2 i j x (z j)).1 (hr j (mem_union_left X hj))
          simpa [hji] using hh
        · have hki : k ≠ i := ne_of_mem_of_not_mem hk hiS
          simpa [hji, hki] using h.1 j hj k hk hkj
    · intro j hj k hk
      have hki : k ≠ i := ne_of_mem_of_not_mem hk hiX
      rcases mem_insert.mp hj with hji | hj
      · subst j
        simpa [hki] using hr k (mem_union_right S hk)
      · have hji : j ≠ i := ne_of_mem_of_not_mem hj hiS
        simpa [hji, hki] using h.2 j hj k hk

/-- The inner integral is a surviving-block indicator times a one-row mass. -/
theorem inner_eq (F : Fiber I J P) (hF : FiberLaws F)
    (τ : I ≃ J) (O S X : Finset I) (ω z : I → P) (i : I)
    (hiS : i ∉ S) (hiX : i ∉ X) :
    (∫⁻ x, (F.passBlock (insert i S) X).indicator (1 : (I → P) → ℝ≥0∞)
      (update z i x) ∂F.absorbed τ O ω i) =
    (F.passBlock S X).indicator (1 : (I → P) → ℝ≥0∞) z *
      F.absorbed τ O ω i (rowChecks F i (S ∪ X) z) := by
  by_cases hz : z ∈ F.passBlock S X
  · rw [Set.indicator_of_mem hz, Pi.one_apply, one_mul]
    have heq : (fun x => (F.passBlock (insert i S) X).indicator
        (1 : (I → P) → ℝ≥0∞) (update z i x)) =
        (rowChecks F i (S ∪ X) z).indicator 1 := by
      funext x
      by_cases hx : x ∈ rowChecks F i (S ∪ X) z
      · rw [Set.indicator_of_mem ((passBlock_update_iff F hF hiS hiX z x).2 ⟨hz, hx⟩),
          Set.indicator_of_mem hx]; rfl
      · rw [Set.indicator_of_notMem (fun h => hx ((passBlock_update_iff F hF hiS hiX z x).1 h).2),
          Set.indicator_of_notMem hx]
    rw [heq, lintegral_indicator (measurableSet_rowChecks F hF i _ z)]
    simp
  · rw [Set.indicator_of_notMem hz, zero_mul]
    have heq : (fun x => (F.passBlock (insert i S) X).indicator
        (1 : (I → P) → ℝ≥0∞) (update z i x)) = 0 := by
      funext x
      exact Set.indicator_of_notMem (fun h => hz ((passBlock_update_iff F hF hiS hiX z x).1 h).1) _
    rw [heq]
    change (∫⁻ _ : P, (0 : ℝ≥0∞) ∂F.absorbed τ O ω i) = 0
    exact lintegral_zero

/-- Combining absorbed and remaining opponents recovers a single restricted mass. -/
theorem absorbed_rowChecks (F : Fiber I J P) (hF : FiberLaws F)
    (τ : I ≃ J) (O T : Finset I) (ω z : I → P) (i : I)
    (hz : ∀ k ∈ O, z k = ω k) :
    F.absorbed τ O ω i (rowChecks F i T z) = F.K i (τ i) (rowChecks F i (O ∪ T) z) := by
  rw [Fiber.absorbed, Measure.restrict_apply (measurableSet_rowChecks F hF i T z)]
  congr 1
  ext x
  simp only [rowChecks, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hT, hO⟩ k (hk | hk)
    · rw [hz k hk]; exact hO k hk
    · exact hT k hk
  · intro h
    refine ⟨fun k hk => h k (Or.inr hk), ?_⟩
    intro k hk
    rw [← hz k hk]
    exact h k (Or.inl hk)

/-- Marginal comparison on supported coordinates; the other coordinates stay fixed. -/
theorem marginal_mono_supported {μ : I → Measure P} [∀ i, SigmaFinite (μ i)]
    {S : Finset I} {Pm : I → Set P} (hnull : ∀ i ∈ S, μ i (Pm i)ᶜ = 0)
    {f g : (I → P) → ℝ≥0∞} (ω : I → P)
    (hfg : ∀ z, (∀ i ∈ S, z i ∈ Pm i) → (∀ i ∉ S, z i = ω i) → f z ≤ g z) :
    lmarginal μ S f ω ≤ lmarginal μ S g ω := by
  apply lintegral_mono_ae
  have hall : ∀ᵐ z ∂(Measure.pi fun i : S => μ i), ∀ i : S, z i ∈ Pm i := by
    rw [ae_all_iff]
    intro i
    have hi : ∀ᵐ x ∂μ i, x ∈ Pm i := by
      rw [ae_iff]; simpa [Set.compl_def] using hnull i i.2
    exact (Measure.tendsto_eval_ae_ae (μ := fun j : S => μ j)).eventually hi
  filter_upwards [hall] with z hz
  apply hfg
  · intro i hi
    simpa [updateFinset, hi] using hz ⟨i, hi⟩
  · intro i hi; simp [updateFinset, hi]

theorem marginal_const_mul {μ : I → Measure P} {S : Finset I}
    {f : (I → P) → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) (ω : I → P) :
    lmarginal μ S (fun z => c * f z) ω = c * lmarginal μ S f ω := by
  exact lintegral_const_mul _ (hf.comp measurable_updateFinset)

end SFLean.Surgery.B3
