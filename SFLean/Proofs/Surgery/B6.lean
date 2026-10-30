module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-! Lemma 7.6(2): the algebraic reverse identity, ported from Probe 4. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J P : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [MeasurableSpace P]
variable (F : Fiber I J P) (hF : FiberLaws F) (hB1 : NodeB1Statement I P) (hSplit : SplitStatement F)

/-- Measurability of division of nonnegative measurable functions. -/
theorem measurable_div_ennreal {f g : (I → P) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => f ω / g ω := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul hg.inv

include hF hB1 hSplit in
theorem reverse_density_algebra (S : Finset I) (π : Equiv.Perm I) (hπ : ∀ i ∉ S, π i = i)
    (rt : (I ≃ J) → ℝ≥0∞) (f : (I ≃ J) → (I → P) → ℝ≥0∞) (hf : ∀ τ, Measurable (f τ))
    (x : I → P) :
    ∑ σ : I ≃ J, ∫⁻ ω, F.Φ univ ω * F.qAct S π rt f σ ω ∂F.pathMeasure σ
      = ∑ τ : I ≃ J, ∫⁻ ω, F.Φ univ ω * (F.cDens S π rt τ ω * f τ ω) ∂F.pathMeasure τ  := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  have hMΦ := (hSplit hF).1
  have hΦsplit := (hSplit hF).2.2.1
  have hsplit := (hSplit hF).2.2.2
  have hMZS (τ : I ≃ J) (T : Finset I) : Measurable (F.ZS τ T) := (hMΦ T).lmarginal _
  have hZS (τ : I ≃ J) (T : Finset I) (y z : I → P) (h : ∀ i ∉ T, y i = z i) :
      F.ZS τ T y = F.ZS τ T z := lmarginal_congr _ _ h
  -- left side: integrate out `ω_S` under the source matching
  have hL : ∀ σ : I ≃ J, ∫⁻ ω, F.Φ univ ω * F.qAct S π rt f σ ω ∂F.pathMeasure σ
      = lmarginal (fun i => F.K i (σ i)) Sᶜ
          (fun ω => F.Φin Sᶜ ω * F.qAct S π rt f σ ω * F.ZS σ S ω) x := by
    intro σ
    refine hsplit σ S ?_ ?_ x
    · unfold Fiber.qAct
      refine measurable_const.mul (measurable_div_ennreal ?_ (hMZS _ S))
      exact ((hMΦ S).mul (hf _)).lmarginal _
    · intro y z hyz
      unfold Fiber.qAct
      rw [lmarginal_congr _ _ hyz, hZS _ S y z hyz]
  -- right side: split `univ = Sᶜ ∪ S` and pull out the factors that do not read `ω_S`
  have hR : ∀ τ : I ≃ J,
      ∫⁻ ω, F.Φ univ ω * (F.cDens S π rt τ ω * f τ ω) ∂F.pathMeasure τ
      = lmarginal (fun i => F.K i (τ i)) Sᶜ
          (fun ω => F.Φin Sᶜ ω * F.cDens S π rt τ ω *
            lmarginal (fun i => F.K i (τ i)) S (fun z => F.Φ S z * f τ z) ω) x := by
    intro τ
    have hU : Sᶜ ∪ S = (univ : Finset I) := compl_sup_eq_top
    have hmeasC : Measurable (F.cDens S π rt τ) :=
      measurable_div_ennreal (measurable_const.mul (hMZS _ S)) (hMZS _ S)
    have h := lmarginal_union (fun i => F.K i (τ i))
      (fun ω => F.Φ univ ω * (F.cDens S π rt τ ω * f τ ω))
      ((hMΦ univ).mul (hmeasC.mul (hf τ))) (disjoint_compl_left : Disjoint Sᶜ S)
    rw [hU] at h
    rw [Fiber.pathMeasure, lintegral_eq_lmarginal_univ x, h]
    refine congrArg (fun H => lmarginal (fun i => F.K i (τ i)) Sᶜ H x) ?_
    funext ω
    have hfun : (fun z => F.Φ univ z * (F.cDens S π rt τ z * f τ z))
        = fun z => (F.Φin Sᶜ z * F.cDens S π rt τ z) * (F.Φ S z * f τ z) := by
      funext z; rw [hΦsplit S z]; ring
    rw [hfun]
    have hind : ∀ y z : I → P, (∀ i ∉ S, y i = z i) →
        F.Φin Sᶜ y * F.cDens S π rt τ y = F.Φin Sᶜ z * F.cDens S π rt τ z := by
      intro y z hyz
      have hΦ : F.Φin Sᶜ y = F.Φin Sᶜ z := by
        have hs : (y ∈ F.passIn Sᶜ) ↔ (z ∈ F.passIn Sᶜ) := by
          simp only [Fiber.passIn, Set.mem_setOf_eq, mem_compl]
          constructor
          · intro h i hi k hk hki; rw [← hyz i hi, ← hyz k hk]; exact h i hi k hk hki
          · intro h i hi k hk hki; rw [hyz i hi, hyz k hk]; exact h i hi k hk hki
        unfold Fiber.Φin
        by_cases hy : y ∈ F.passIn Sᶜ
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hs.1 hy)]; rfl
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy (hs.2 h))]
      unfold Fiber.cDens
      rw [hΦ, hZS _ S y z hyz, hZS τ S y z hyz]
    exact hB1.2.1 (f := fun z => F.Φ S z * f τ z) hind ((hMΦ S).mul (hf τ)) ω
  simp_rw [hL, hR]
  -- reindex the source matching: `σ = τπ⁻¹`, so `σπ = τ`
  rw [← Fintype.sum_equiv (ractEquiv π⁻¹) _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hσπ : ract (ract τ π⁻¹) π = τ := by ext i; simp [ract]
  have hoff : ∀ i ∈ Sᶜ, F.K i (ract τ π⁻¹ i) = F.K i (τ i) := by
    intro i hi
    have hi' : i ∉ S := by simpa using hi
    have : π⁻¹ i = i := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact (hπ i hi').symm
    simp [ract, this]
  simp only [ractEquiv, Equiv.coe_fn_mk]
  rw [hB1.1 hoff]
  refine congrArg (fun H => lmarginal (fun i => F.K i (τ i)) Sᶜ H x) ?_
  funext ω
  unfold Fiber.qAct Fiber.cDens
  rw [hσπ]
  simp only [div_eq_mul_inv]
  ring


/-- The complete general reverse-identity node, with all dependencies explicit. -/
theorem node_b6 (F : Fiber I J P) : NodeB6Statement F := by
  intro hB1 hSplit hF S π hπ rt f hf x
  exact reverse_density_algebra F hF hB1 hSplit S π hπ rt f hf x

end SFLean.Surgery
