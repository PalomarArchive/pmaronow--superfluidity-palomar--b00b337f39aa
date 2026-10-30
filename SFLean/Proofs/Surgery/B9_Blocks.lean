module

public import SFLean.Proofs.Surgery.B9_Local

@[expose] public section

/-! Absorbed representation and deletion of internal rows. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J P : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace P]

/-- The empty-opponent block integrand is the internal-check indicator. -/
theorem b9_empty_block_integrand (F : Fiber I J P) (W : Finset I) :
    (F.passBlock W ∅).indicator (1 : (I → P) → ℝ≥0∞) = F.Φin W := by
  have he : F.passBlock W ∅ = F.passIn W := by ext z; simp [Fiber.passBlock,Fiber.passIn]
  rw [he]; rfl

/-- Absorbing all outside checks is exactly restriction of the coordinate product law. -/
theorem b9_union_absorbed (F : Fiber I J P) (hF : FiberLaws F)
    (τ : I ≃ J) (U : Finset I) (ω : I → P) :
    F.ZS τ U ω = F.ZBlock τ Uᶜ U ∅ ω := by
  letI (i : I) : IsFiniteMeasure (F.K i (τ i)) := hF.1 i (τ i)
  let A : U → Set P := fun i => {x | ∀ k ∈ Uᶜ, (x,ω k) ∈ F.ok i k}
  have hA : ∀ i : U, MeasurableSet (A i) := by
    intro i
    have he : A i = ⋂ k ∈ Uᶜ, (fun x => (x,ω k)) ⁻¹' F.ok i k := by ext x; simp [A]
    rw [he]
    exact MeasurableSet.biInter (Set.to_countable _) fun k _ =>
      (measurable_id.prodMk measurable_const) (hF.2.2.2.1 i k)
  have hp : Measure.pi (fun i : U => F.absorbed τ Uᶜ ω i) =
      (Measure.pi fun i : U => F.K i (τ i)).restrict (Set.univ.pi A) := by
    exact (Measure.restrict_pi_pi (fun i : U => F.K i (τ i)) A).symm
  unfold Fiber.ZS Fiber.ZBlock
  rw [b9_empty_block_integrand]
  change (∫⁻ y : U → P, F.Φ U (updateFinset ω U y) ∂Measure.pi (fun i : U => F.K i (τ i))) =
    ∫⁻ y : U → P, F.Φin U (updateFinset ω U y) ∂Measure.pi (fun i : U => F.absorbed τ Uᶜ ω i)
  rw [hp, ← lintegral_indicator (MeasurableSet.univ_pi hA)]
  apply lintegral_congr
  intro y
  let z := updateFinset ω U y
  have he : z ∈ F.passSet U ↔ z ∈ F.passIn U ∧ y ∈ Set.univ.pi A := by
    constructor
    · intro h
      constructor
      · exact fun i hi k hk hki => h i hi k hki
      · intro i _ k hk
        have hki : k ≠ (i : I) := fun he => (mem_compl.mp hk) (he ▸ i.2)
        simpa [z, updateFinset, i.2, mem_compl.mp hk] using h i i.2 k hki
    · rintro ⟨hin,hout⟩ i hi k hki
      by_cases hk : k ∈ U
      · exact hin i hi k hk hki
      · have he := hout ⟨i,hi⟩ (Set.mem_univ _) k (mem_compl.mpr hk)
        simpa [z, updateFinset, hi, hk] using he
  by_cases hin : z ∈ F.passIn U <;> by_cases hout : y ∈ Set.univ.pi A <;>
    simp [Fiber.Φ, Fiber.Φin, Set.indicator, he, hin, hout, z]

/-- Deleting one integrated row costs at most its total coordinate mass. -/
theorem b9_insert_upper (F : Fiber I J P) (hF : FiberLaws F)
    (μ : I → Measure P) [∀ i, IsFiniteMeasure (μ i)] (W : Finset I) (i : I)
    (hi : i ∉ W) (z : I → P) :
    lmarginal μ (insert i W) (F.Φin (insert i W)) z ≤
      μ i Set.univ * lmarginal μ W (F.Φin W) z := by
  rw [lmarginal_insert' (μ := μ) _ (b9_measurable_internal F hF _) hi]
  simp_rw [b9_internal_insert_integral F hF hi]
  unfold lmarginal
  have hm : Measurable (fun y : (k : W) → P => F.Φin W (updateFinset z W y)) :=
    (b9_measurable_internal F hF W).comp measurable_updateFinset
  rw [← lintegral_const_mul (μ i Set.univ) hm]
  apply lintegral_mono
  intro y
  calc
    _ ≤ F.Φin W (updateFinset z W y) * μ i Set.univ :=
      mul_le_mul' le_rfl (measure_mono (Set.subset_univ _))
    _ = _ := mul_comm _ _

/-- Deleting a finite set of integrated rows gives the product of their masses. -/
theorem b9_block_upper (F : Fiber I J P) (hF : FiberLaws F)
    (μ : I → Measure P) [∀ i, IsFiniteMeasure (μ i)] (T C : Finset I)
    (hTC : Disjoint T C) (z : I → P) :
    lmarginal μ (T ∪ C) (F.Φin (T ∪ C)) z ≤
      (∏ i ∈ C, μ i Set.univ) * lmarginal μ T (F.Φin T) z := by
  revert hTC
  induction C using Finset.induction with
  | empty => intro _; simp
  | @insert i C hi ih =>
    intro hTC
    have hiT : i ∉ T := fun hit => (Finset.disjoint_left.mp hTC hit) (mem_insert_self _ _)
    have hiW : i ∉ T ∪ C := by simpa using And.intro hiT hi
    have hb := b9_insert_upper F hF μ (T ∪ C) i hiW z
    rw [Finset.prod_insert hi]
    calc
      _ ≤ μ i Set.univ * lmarginal μ (T ∪ C) (F.Φin (T ∪ C)) z := by
        simpa [union_insert] using hb
      _ ≤ μ i Set.univ * ((∏ j ∈ C, μ j Set.univ) * lmarginal μ T (F.Φin T) z) :=
        mul_le_mul' le_rfl (ih (hTC.mono_right (subset_insert _ _)))
      _ = _ := by ring

/-- Block normalizers depend on the matching only through its integrated rows. -/
theorem b9_block_matching_congr (F : Fiber I J P) (τ τ' : I ≃ J)
    (O W : Finset I) (ω : I → P) (he : ∀ i ∈ W, τ i = τ' i) :
    F.ZBlock τ O W ∅ ω = F.ZBlock τ' O W ∅ ω := by
  unfold Fiber.ZBlock lmarginal
  have hm : (Measure.pi fun i : W => F.absorbed τ O ω i) =
      Measure.pi fun i : W => F.absorbed τ' O ω i := by
    congr 1
    funext i
    unfold Fiber.absorbed
    rw [he i i.2]
  rw [hm]

end SFLean.Surgery
