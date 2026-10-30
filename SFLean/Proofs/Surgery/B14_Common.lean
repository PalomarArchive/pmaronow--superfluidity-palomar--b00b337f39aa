module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section

/-! Measurability and normalization for the fixed-fiber kernel bridge. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B14
variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [MeasurableSpace P]

lemma measurable_state {β : Type*} [MeasurableSpace β]
    {f : (I ≃ J) → (I → P) → β} (hf : ∀ τ, Measurable (f τ)) :
    Measurable (fun x : State I J P => f x.matching x.paths) := by
  have h := @measurable_from_prod_countable_right (I ≃ J) (I → P) β ⊤
    inferInstance inferInstance inferInstance inferInstance
    (fun z => f z.1 z.2) hf
  exact h.comp (comap_measurable _)

lemma measurable_paths : Measurable (fun x : State I J P => x.paths) :=
  measurable_state (fun _ => measurable_id)

lemma measurable_mk {α : Type*} [MeasurableSpace α] (τ : I ≃ J)
    {f : α → (I → P)} (hf : Measurable f) :
    Measurable (fun x => (⟨τ, f x⟩ : State I J P)) := by
  let : MeasurableSpace (I ≃ J) := ⊤
  exact measurable_comap_iff.mpr (measurable_const.prodMk hf)

lemma measurable_phi (F : Fiber I J P) (hF : FiberLaws F) (S : Finset I) :
    Measurable (F.Φ S) := by
  have hs : F.passSet S = ⋂ i ∈ S, ⋂ k, ⋂ (_ : k ≠ i),
      (fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k := by
    ext ω; simp [Fiber.passSet]
  refine measurable_one.indicator ?_
  rw [hs]
  exact MeasurableSet.biInter (Set.to_countable _) fun i _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF.2.2.2.1 i k)

lemma measurable_zs (F : Fiber I J P) (hF : FiberLaws F) (τ : I ≃ J) (S : Finset I) :
    Measurable (F.ZS τ S) := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  exact (measurable_phi F hF S).lmarginal _

lemma probability_mu (F : Fiber I J P) (hF : FiberBase F) :
    IsProbabilityMeasure F.μE := by
  constructor
  have hmass : F.μE Set.univ = F.Ξ⁻¹ * F.Ξ := by
    simp only [Fiber.μE, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    congr 1
    apply sum_congr rfl
    intro τ _
    have hm : Measurable (fun ω : I → P => State.mk τ ω) := measurable_mk τ measurable_id
    rw [Measure.map_apply hm MeasurableSet.univ,
      Set.preimage_univ]
    simp [Fiber.M, Fiber.Z, withDensity_apply]
  rw [hmass, ENNReal.inv_mul_cancel hF.2.1.ne' hF.2.2]

lemma matching_memLp (F : Fiber I J P) (hF : FiberBase F) (g : (I ≃ J) → ℝ) :
    MemLp (fun x : State I J P => g x.matching) 2 F.μE := by
  letI := probability_mu F hF
  apply MemLp.of_bound (measurable_state (fun _ => measurable_const)).aestronglyMeasurable
    (∑ τ : I ≃ J, |g τ|)
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using
      (single_le_sum (fun τ _ => abs_nonneg (g τ)) (mem_univ x.matching))

end SFLean.Surgery.B14
