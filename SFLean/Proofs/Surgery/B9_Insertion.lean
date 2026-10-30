module

public import SFLean.Proofs.Surgery.B9_Upper

@[expose] public section

/-! Internal-block insertion estimates used for the composed matching. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J P : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace P]

/-- Internal checks are measurable on every finite block. -/
theorem b9_measurable_internal (F : Fiber I J P) (hF : FiberLaws F) (W : Finset I) :
    Measurable (F.Φin W) := by
  have he : F.passIn W = ⋂ i ∈ W, ⋂ k ∈ W, ⋂ (_ : k ≠ i),
      (fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k := by
    ext ω; simp [Fiber.passIn]
  apply measurable_one.indicator
  rw [he]
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
  refine MeasurableSet.biInter (Set.to_countable _) fun k _ => ?_
  refine MeasurableSet.iInter fun _ => ?_
  exact ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF.2.2.2.1 i k)

/-- Separate the newly inserted row from all old internal checks. -/
theorem b9_internal_insert_iff (F : Fiber I J P) (hF : FiberLaws F)
    {W : Finset I} {i : I} (hi : i ∉ W) (z : I → P) (x : P) :
    update z i x ∈ F.passIn (insert i W) ↔
      z ∈ F.passIn W ∧ ∀ k ∈ W, (x,z k) ∈ F.ok i k := by
  constructor
  · intro h
    constructor
    · intro j hj k hk hkj
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      have hki : k ≠ i := ne_of_mem_of_not_mem hk hi
      simpa [hji, hki] using h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hkj
    · intro k hk
      have hki : k ≠ i := ne_of_mem_of_not_mem hk hi
      simpa [hki] using h i (mem_insert_self _ _) k (mem_insert_of_mem hk) hki
  · rintro ⟨hW, hnew⟩ j hj k hk hkj
    rcases mem_insert.mp hj with hji | hj
    · have hki : k ≠ i := by simpa [hji] using hkj
      have hkW := (mem_insert.mp hk).resolve_left hki
      simpa [hji, hki] using hnew k hkW
    · have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      rcases mem_insert.mp hk with hki | hk
      · have hs := (hF.2.2.2.2 i j x (z j)).mp (hnew j hj)
        simpa [hki, hji] using hs
      · have hki : k ≠ i := ne_of_mem_of_not_mem hk hi
        simpa [hji, hki] using hW j hj k hk hkj

/-- The inserted row's conditional check integral, before any estimate. -/
theorem b9_internal_insert_integral (F : Fiber I J P) (hF : FiberLaws F)
    {W : Finset I} {i : I} (hi : i ∉ W) (z : I → P) (μ : Measure P) :
    (∫⁻ x, F.Φin (insert i W) (update z i x) ∂μ) =
      F.Φin W z * μ {x | ∀ k ∈ W, (x,z k) ∈ F.ok i k} := by
  let A : Set P := {x | ∀ k ∈ W, (x,z k) ∈ F.ok i k}
  have hA : MeasurableSet A := by
    have he : A = ⋂ k ∈ W, (fun x => (x,z k)) ⁻¹' F.ok i k := by ext x; simp [A]
    rw [he]
    refine MeasurableSet.biInter (Set.to_countable _) fun k _ => ?_
    exact (measurable_id.prodMk measurable_const) (hF.2.2.2.1 i k)
  have he : (fun x => F.Φin (insert i W) (update z i x)) =
      fun x => F.Φin W z * A.indicator 1 x := by
    funext x
    have hiff := b9_internal_insert_iff F hF hi z x
    by_cases hW : z ∈ F.passIn W <;> by_cases hx : x ∈ A <;>
      simp [Fiber.Φin, Set.indicator, hiff, hW, A, Set.mem_ofPred_eq] at hx ⊢
  rw [he, lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA]

/-- A one-row conditional lower bound persists after integrating the other rows. -/
theorem b9_insert_lower (F : Fiber I J P) (hF : FiberLaws F)
    (μ : I → Measure P) [∀ i, IsFiniteMeasure (μ i)]
    (Pm : I → Set P) (W : Finset I) (i : I) (hi : i ∉ W)
    (hnull : ∀ k ∈ W, μ k (Pm k)ᶜ = 0) (α : ℝ≥0∞)
    (hrow : ∀ z : I → P, (∀ k ∈ W, z k ∈ Pm k) →
      α * μ i Set.univ ≤ μ i {x | ∀ k ∈ W, (x,z k) ∈ F.ok i k}) (z : I → P) :
    (α * μ i Set.univ) * lmarginal μ W (F.Φin W) z ≤
      lmarginal μ (insert i W) (F.Φin (insert i W)) z := by
  rw [lmarginal_insert' (μ := μ) _ (b9_measurable_internal F hF _) hi]
  simp_rw [b9_internal_insert_integral F hF hi]
  unfold lmarginal
  have hm : Measurable (fun y : (k : W) → P => F.Φin W (updateFinset z W y)) :=
    (b9_measurable_internal F hF W).comp measurable_updateFinset
  rw [← lintegral_const_mul (α * μ i Set.univ) hm]
  apply lintegral_mono_ae
  have hall : ∀ᵐ y ∂(Measure.pi fun k : W => μ k), ∀ k : W, y k ∈ Pm k := by
    rw [ae_all_iff]
    intro k
    have hk : ∀ᵐ x ∂μ k, x ∈ Pm k := by rw [ae_iff]; exact hnull k k.2
    exact (Measure.tendsto_eval_ae_ae (μ := fun k : W => μ k)).eventually hk
  filter_upwards [hall] with y hy
  have hp : ∀ k ∈ W, updateFinset z W y k ∈ Pm k := by
    intro k hk; simpa [updateFinset, hk] using hy ⟨k,hk⟩
  calc
    _ ≤ μ i {x | ∀ k ∈ W, (x,updateFinset z W y k) ∈ F.ok i k} *
        F.Φin W (updateFinset z W y) := mul_le_mul' (hrow _ hp) le_rfl
    _ = _ := mul_comm _ _

/-- Insert a finite collection of rows with a uniform conditional retention factor. -/
theorem b9_block_lower (F : Fiber I J P) (hF : FiberLaws F)
    (μ : I → Measure P) [∀ i, IsFiniteMeasure (μ i)]
    (Pm : I → Set P) (U T C : Finset I) (hTU : T ⊆ U) (hCU : C ⊆ U)
    (hTC : Disjoint T C) (hnull : ∀ k ∈ U, μ k (Pm k)ᶜ = 0) (α : ℝ≥0∞)
    (hrow : ∀ i ∈ U, ∀ W : Finset I, W ⊆ U → i ∉ W →
      ∀ z : I → P, (∀ k ∈ W, z k ∈ Pm k) →
      α * μ i Set.univ ≤ μ i {x | ∀ k ∈ W, (x,z k) ∈ F.ok i k}) (z : I → P) :
    α ^ C.card * (∏ i ∈ C, μ i Set.univ) * lmarginal μ T (F.Φin T) z ≤
      lmarginal μ (T ∪ C) (F.Φin (T ∪ C)) z := by
  revert hCU hTC
  induction C using Finset.induction with
  | empty => intro _ _; simp
  | @insert i C hi ih =>
    intro hCU hTC
    have hiU : i ∈ U := hCU (mem_insert_self _ _)
    have hC : C ⊆ U := (subset_insert i C).trans hCU
    have hTC' : Disjoint T C := hTC.mono_right (subset_insert _ _)
    have hiT : i ∉ T := fun hit => (Finset.disjoint_left.mp hTC hit) (mem_insert_self _ _)
    have hiW : i ∉ T ∪ C := by simpa using And.intro hiT hi
    have hWU : T ∪ C ⊆ U := union_subset hTU hC
    have hb := b9_insert_lower F hF μ Pm (T ∪ C) i hiW
      (fun k hk => hnull k (hWU hk)) α (hrow i hiU (T ∪ C) hWU hiW) z
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi]
    calc
      _ = (α * μ i Set.univ) * (α ^ C.card * (∏ j ∈ C, μ j Set.univ) *
          lmarginal μ T (F.Φin T) z) := by rw [pow_succ]; ring
      _ ≤ (α * μ i Set.univ) * lmarginal μ (T ∪ C) (F.Φin (T ∪ C)) z :=
        mul_le_mul' le_rfl (ih hC hTC')
      _ ≤ _ := by simpa [union_insert] using hb

end SFLean.Surgery
