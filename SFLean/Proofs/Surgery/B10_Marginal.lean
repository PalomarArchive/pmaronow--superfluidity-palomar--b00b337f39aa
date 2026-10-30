module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-! Marginal tools for the source-quadruple proof of Lemma 7.8. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B10
variable {I J P : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace P]
variable (F : Fiber I J P) (hF : FiberLaws F)
include hF

theorem measurableSet_passSet (S : Finset I) : MeasurableSet (F.passSet S) := by
  have : F.passSet S = ⋂ i ∈ S, ⋂ k, ⋂ (_ : k ≠ i),
      (fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k := by
    ext ω; simp [Fiber.passSet]
  rw [this]
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  exact ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF.2.2.2.1 i k)

theorem measurable_Φ (S : Finset I) : Measurable (F.Φ S) :=
  measurable_one.indicator (measurableSet_passSet F hF S)

theorem measurable_ZS (τ : I ≃ J) (S : Finset I) : Measurable (F.ZS τ S) := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  exact (measurable_Φ F hF S).lmarginal _


theorem measurable_Φin (T : Finset I) : Measurable (F.Φin T) := by
  have : F.passIn T = ⋂ i ∈ T, ⋂ k ∈ T, ⋂ (_ : k ≠ i),
      (fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k := by
    ext ω; simp [Fiber.passIn]
  refine measurable_one.indicator ?_
  rw [this]
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
  refine MeasurableSet.biInter (Set.to_countable _) fun k _ => ?_
  refine MeasurableSet.iInter fun _ => ?_
  exact ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF.2.2.2.1 i k)

/-- (7.3): `∏_{all pairs} h = ∏_{pairs ⊂ Sᶜ} h · ∏_{pairs meeting S} h`. -/
theorem Φ_univ_split (S : Finset I) (ω : I → P) :
    F.Φ univ ω = F.Φin Sᶜ ω * F.Φ S ω := by
  have hset : F.passSet univ = F.passIn Sᶜ ∩ F.passSet S := by
    ext ω
    simp only [Fiber.passSet, Fiber.passIn, Set.mem_setOf_eq, Set.mem_inter_iff, mem_univ, true_implies,
      mem_compl]
    constructor
    · intro h
      exact ⟨fun i _ k _ hki => h i k hki, fun i _ k hki => h i k hki⟩
    · rintro ⟨hin, hS⟩ i k hki
      by_cases hi : i ∈ S
      · exact hS i hi k hki
      · by_cases hk : k ∈ S
        · exact (hF.2.2.2.2 k i (ω k) (ω i)).1 (hS k hk i (Ne.symm hki))
        · exact hin i hi k hk hki
  unfold Fiber.Φ Fiber.Φin
  rw [hset]
  by_cases h1 : ω ∈ F.passIn Sᶜ <;> by_cases h2 : ω ∈ F.passSet S
  · rw [Set.indicator_of_mem (Set.mem_inter h1 h2), Set.indicator_of_mem h1, Set.indicator_of_mem h2]; simp
  · rw [Set.indicator_of_notMem (fun h => h2 h.2), Set.indicator_of_notMem h2]; simp
  · rw [Set.indicator_of_notMem (fun h => h1 h.1), Set.indicator_of_notMem h1]; simp
  · rw [Set.indicator_of_notMem (fun h => h1 h.1), Set.indicator_of_notMem h1]; simp


omit hF in
theorem internal_indep (S : Finset I) (x y : I → P)
    (hxy : ∀ i ∉ S, x i = y i) : F.Φin Sᶜ x = F.Φin Sᶜ y := by
  have hs : (x ∈ F.passIn Sᶜ) ↔ (y ∈ F.passIn Sᶜ) := by
    simp only [Fiber.passIn, Set.mem_setOf_eq, mem_compl]
    constructor
    · intro h i hi k hk hki; rw [← hxy i hi, ← hxy k hk]; exact h i hi k hk hki
    · intro h i hi k hk hki; rw [hxy i hi, hxy k hk]; exact h i hi k hk hki
  unfold Fiber.Φin
  by_cases hx : x ∈ F.passIn Sᶜ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hs.1 hx)]; rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hs.2 h))]

omit hF in
theorem marginal_mul {μ : I → Measure P} {S : Finset I}
    {g f : (I → P) → ℝ≥0∞}
    (hg : ∀ x y : I → P, (∀ i ∉ S, x i = y i) → g x = g y)
    (hf : Measurable f) (x : I → P) :
    lmarginal μ S (fun z => g z * f z) x = g x * lmarginal μ S f x := by
  simp only [lmarginal]
  have hx : ∀ y : S → P, g (updateFinset x S y) = g x := by
    intro y
    apply hg
    intro i hi
    simp [updateFinset, hi]
  simp_rw [hx]
  exact lintegral_const_mul _ (hf.comp measurable_updateFinset)

omit hF in
theorem marginal_congr_measure {μ ν : I → Measure P} {S : Finset I}
    (h : ∀ i ∈ S, μ i = ν i) (f : (I → P) → ℝ≥0∞) :
    lmarginal μ S f = lmarginal ν S f := by
  ext x
  simp only [lmarginal]
  have : (Measure.pi fun i : S => μ i) = Measure.pi fun i : S => ν i := by
    congr 1; funext i; exact h i i.2
  rw [this]

theorem marginal_mono_permitted (τ : I ≃ J) (S : Finset I)
    {f g : (I → P) → ℝ≥0∞} (x : I → P)
    (hfg : ∀ y : I → P, F.PermittedOn τ S y → f y ≤ g y) :
    lmarginal (fun i => F.K i (τ i)) S f x ≤
      lmarginal (fun i => F.K i (τ i)) S g x := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  apply lintegral_mono_ae
  have hall : ∀ᵐ y ∂(Measure.pi fun i : S => F.K i (τ i)),
      ∀ i : S, y i ∈ F.permitted i (τ i) := by
    rw [ae_all_iff]
    intro i
    have hi : ∀ᵐ z ∂F.K i (τ i), z ∈ F.permitted i (τ i) := by
      rw [ae_iff]
      simpa [Set.compl_def] using hF.2.2.1 i (τ i)
    exact (Measure.tendsto_eval_ae_ae (μ := fun j : S => F.K j (τ j))).eventually hi
  filter_upwards [hall] with y hy
  apply hfg
  intro i hi
  simpa [updateFinset, hi] using hy ⟨i, hi⟩

theorem split_test (τ : I ≃ J) (S : Finset I) {f : (I → P) → ℝ≥0∞}
    (hf : Measurable f) (x : I → P) :
    (∫⁻ ω, F.Φ univ ω * f ω ∂F.pathMeasure τ) =
      lmarginal (fun i => F.K i (τ i)) Sᶜ
        (fun ω => F.Φin Sᶜ ω *
          lmarginal (fun i => F.K i (τ i)) S (fun z => F.Φ S z * f z) ω) x := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  have hU : Sᶜ ∪ S = (univ : Finset I) := compl_sup_eq_top
  have h := lmarginal_union (fun i => F.K i (τ i))
    (fun ω => F.Φ univ ω * f ω) ((measurable_Φ F hF univ).mul hf)
    (disjoint_compl_left : Disjoint Sᶜ S)
  rw [hU] at h
  rw [Fiber.pathMeasure, lintegral_eq_lmarginal_univ x, h]
  congr 1
  funext ω
  have heq : (fun z => F.Φ univ z * f z) =
      fun z => F.Φin Sᶜ z * (F.Φ S z * f z) := by
    funext z; rw [Φ_univ_split F hF S z]; ring
  rw [heq]
  exact marginal_mul (internal_indep F S) ((measurable_Φ F hF S).mul hf) ω

theorem partition_split (τ : I ≃ J) (S : Finset I) (x : I → P) :
    F.Z τ = lmarginal (fun i => F.K i (τ i)) Sᶜ
      (fun ω => F.Φin Sᶜ ω * F.ZS τ S ω) x := by
  simpa [Fiber.Z, Fiber.ZS] using split_test F hF τ S measurable_one x

end SFLean.Surgery.B10
