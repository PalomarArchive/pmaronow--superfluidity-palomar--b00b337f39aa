module

public import SFLean.W.AMM34.Product
public import Mathlib.GroupTheory.Perm.Cycle.Factors

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Equiv.Perm
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM34

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

def cycleBlock (π : Equiv.Perm ι) (i : ι) : Option π.cycleFactorsFinset :=
  if h : i ∈ π.support then
    some ⟨π.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩ else none

theorem cycleBlock_none (π : Equiv.Perm ι) (i : ι) :
    cycleBlock π i = none ↔ π i = i := by
  simp [cycleBlock, mem_support]

theorem cycleBlock_some (π : Equiv.Perm ι) (c : π.cycleFactorsFinset) (i : ι) :
    cycleBlock π i = some c ↔ i ∈ c.val.support := by
  by_cases hi : i ∈ π.support
  · simp only [cycleBlock, dite_eq_left hi, Option.some.injEq, Subtype.ext_iff]
    rw [eq_comm]
    exact eq_cycleOf_of_mem_cycleFactorsFinset_iff π c.val c.property i
  · simp only [cycleBlock, dite_eq_right hi, reduceCtorEq, false_iff]
    exact fun h => hi (mem_cycleFactorsFinset_support_le c.property h)

theorem cycleBlock_apply (π : Equiv.Perm ι) (i : ι) :
    cycleBlock π (π i) = cycleBlock π i := by
  by_cases hi : i ∈ π.support
  · simp only [cycleBlock, dite_eq_left hi, dite_eq_left (apply_mem_support.mpr hi)]
    congr 2
    exact cycleOf_self_apply π i
  · have he := notMem_support.mp hi
    rw [he]

def blockNext (π : Equiv.Perm ι) (b : Option π.cycleFactorsFinset)
    (i : {i // cycleBlock π i = b}) : {i // cycleBlock π i = b} :=
  ⟨π i, (cycleBlock_apply π i).trans i.property⟩

def blockProduct (π : Equiv.Perm ι) (K : E → E → ℝ≥0∞)
    (b : Option π.cycleFactorsFinset) (w : {i // cycleBlock π i = b} → E) : ℝ≥0∞ :=
  ∏ i, K (w i) (w (blockNext π b i))

def supportProduct (c : Equiv.Perm ι) (K : E → E → ℝ≥0∞)
    (w : c.support → E) : ℝ≥0∞ :=
  ∏ i, K (w i) (w ⟨c i, apply_mem_support.mpr i.property⟩)

variable [MeasurableSpace E]

theorem blockProduct_measurable (π : Equiv.Perm ι) (K : E → E → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) (b : Option π.cycleFactorsFinset) :
    Measurable (blockProduct π K b) := by
  unfold blockProduct
  apply Finset.measurable_prod
  intro i _
  change Measurable ((Function.uncurry K) ∘
    (fun w : {i // cycleBlock π i = b} → E => (w i, w (blockNext π b i))))
  exact hK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply (blockNext π b i)))

theorem permutation_integral_blocks (μ : Measure E) [SigmaFinite μ]
    (π : Equiv.Perm ι) (K : E → E → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) :
    (∫⁻ w, ∏ i, K (w i) (w (π i)) ∂Measure.pi (fun _ : ι => μ)) =
      ∏ b : Option π.cycleFactorsFinset,
        ∫⁻ w, blockProduct π K b w ∂Measure.pi (fun _ => μ) := by
  calc
    _ = ∫⁻ w, ∏ b : Option π.cycleFactorsFinset,
        blockProduct π K b (fun i => w i.val) ∂Measure.pi (fun _ : ι => μ) := by
      apply lintegral_congr
      intro w
      symm
      exact Fintype.prod_fiberwise (cycleBlock π) (fun i => K (w i) (w (π i)))
    _ = _ := by
      convert! lintegral_fiber_prod μ (cycleBlock π) (blockProduct π K)
        (blockProduct_measurable π K hK)

theorem fixed_block_integral (μ : Measure E) [SigmaFinite μ]
    (π : Equiv.Perm ι) (K : E → E → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) :
    (∫⁻ w, blockProduct π K none w ∂Measure.pi (fun _ => μ)) =
      (∫⁻ x, K x x ∂μ) ^ (Fintype.card ι - π.support.card) := by
  have he (i : {i // cycleBlock π i = none}) : blockNext π none i = i := by
    apply Subtype.ext
    exact (cycleBlock_none π i).mp i.property
  simp only [blockProduct, he]
  rw [lintegral_dep_prod (fun _ : {i // cycleBlock π i = none} => μ)
    (fun _ x => K x x) (fun _ => hK.comp (measurable_id.prodMk measurable_id))]
  simp only [Finset.prod_const, Finset.card_univ]
  congr 1
  rw [Fintype.card_subtype]
  have hs : Finset.univ.filter (fun i => cycleBlock π i = none) =
      Finset.univ \ π.support := by
    ext i
    simp [cycleBlock_none, mem_support]
  rw [hs, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

def cycleFiberEquiv (π : Equiv.Perm ι) (c : π.cycleFactorsFinset) :
    {i // cycleBlock π i = some c} ≃ c.val.support where
  toFun i := ⟨i, (cycleBlock_some π c i).mp i.property⟩
  invFun i := ⟨i, (cycleBlock_some π c i).mpr i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cycle_block_integral (μ : Measure E) [SigmaFinite μ]
    (π : Equiv.Perm ι) (K : E → E → ℝ≥0∞) (c : π.cycleFactorsFinset) :
    (∫⁻ w, blockProduct π K (some c) w ∂Measure.pi (fun _ => μ)) =
      ∫⁻ w, supportProduct c.val K w ∂Measure.pi (fun _ => μ) := by
  let e := cycleFiberEquiv π c
  have h := measurePreserving_piCongrLeft (fun _ : c.val.support => μ) e
  rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  apply lintegral_congr
  intro w
  unfold blockProduct supportProduct
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  congr 1
  apply Subtype.ext
  exact ((mem_cycleFactorsFinset_iff.mp c.property).2 i
    ((cycleBlock_some π c i).mp i.property)).symm

theorem permutation_integral_cycles (μ : Measure E) [SigmaFinite μ]
    (π : Equiv.Perm ι) (K : E → E → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) :
    (∫⁻ w, ∏ i, K (w i) (w (π i)) ∂Measure.pi (fun _ : ι => μ)) =
      (∫⁻ x, K x x ∂μ) ^ (Fintype.card ι - π.support.card) *
        ∏ c : π.cycleFactorsFinset,
          ∫⁻ w, supportProduct c.val K w ∂Measure.pi (fun _ => μ) := by
  rw [permutation_integral_blocks μ π K hK, Fintype.prod_option,
    fixed_block_integral μ π K hK]
  congr 1
  exact Finset.prod_congr rfl (fun c _ => cycle_block_integral μ π K c)

end SFLean.Full.W.AMM34
