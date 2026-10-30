module

public import SFLean.Full.Torus.Exposure
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX013
open SFLean.Full.Torus

theorem listChoices_nonempty (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    (listChoices p s v).Nonempty := by
  classical
  unfold listChoices
  split_ifs
  · refine ⟨⟨(eligibleRows p s v).toList.take (p.m * p.M)⟩, ?_⟩
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨(eligibleRows p s v).toList, List.mem_permutations.mpr (List.Perm.refl _), rfl⟩
  · exact Finset.singleton_nonempty _

theorem listLaw_probability (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    IsProbabilityMeasure (listLaw p s v) := by
  classical
  constructor
  rw [listLaw, Measure.smul_apply, smul_eq_mul]
  simp only [Measure.finset_sum_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (listChoices_nonempty p s v).card_pos.ne')
    (by simp)

theorem listLaw_supported (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    ∀ᵐ L ∂listLaw p s v, L ∈ listChoices p s v := by
  classical
  apply Measure.ae_smul_measure
  apply ae_finsetSum_measure_iff.2
  intro L hL
  exact (ae_dirac_iff (by trivial)).2 hL

theorem allocationLaw_probability (p : SlabParams) (s : SlabSample p) :
    IsProbabilityMeasure (allocationLaw p s) := by
  letI : ∀ v, IsProbabilityMeasure (listLaw p s v) := listLaw_probability p s
  unfold allocationLaw
  infer_instance

theorem allocationLaw_supported (p : SlabParams) (s : SlabSample p) :
    ∀ᵐ L ∂allocationLaw p s, ∀ v, L v ∈ listChoices p s v := by
  letI : ∀ v, IsProbabilityMeasure (listLaw p s v) := listLaw_probability p s
  exact Filter.eventually_all.2 fun v =>
    (Measure.tendsto_eval_ae_ae (μ := listLaw p s) (i := v)).eventually
      (listLaw_supported p s v)

end SFLean.Full.W.LTX013
