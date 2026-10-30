module

public import SFLean.Full.Fix2.LTOR.SamplingNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.F2LTO015
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem listChoices_nonempty (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    (listChoices p s v).Nonempty := by
  classical
  unfold listChoices
  split_ifs with h
  · refine ⟨⟨(eligibleRows p s v).toList.take (p.m*p.M)⟩, ?_⟩
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨(eligibleRows p s v).toList,
      List.mem_permutations.mpr (List.Perm.refl _), rfl⟩
  · exact Finset.singleton_nonempty _

theorem listLaw_probability (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    IsProbabilityMeasure (listLaw p s v) := by
  classical
  constructor
  have hne : ((listChoices p s v).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (listChoices_nonempty p s v).card_pos.ne'
  simpa [listLaw, Measure.smul_apply, Measure.finsetSum_apply] using
    ENNReal.inv_mul_cancel hne (by simp)

theorem listLaw_supported (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    ∀ᵐ L ∂listLaw p s v, L ∈ listChoices p s v := by
  classical
  unfold listLaw
  apply Measure.ae_smul_measure
  simp only [ae_finsetSum_measure_iff]
  intro L hL
  simpa using hL

def block (p : SlabParams) (a : ℕ) (L : LabelList p) : Finset (Row p) :=
  ((L.entries.drop ((a-1)*p.M)).take p.M).toFinset

theorem block_spec (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (hsize : p.m*p.M ≤ (eligibleRows p s v).card) (a : ℕ)
    (ha : a ∈ Finset.Icc 1 p.m) (L : LabelList p) (hL : L ∈ listChoices p s v) :
    block p a L ⊆ eligibleRows p s v ∧ (block p a L).card = p.M := by
  classical
  rw [listChoices, ite_eq_left hsize] at hL
  obtain ⟨l, hl, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
  have hperm := List.mem_permutations.mp hl
  have hlen : l.length = (eligibleRows p s v).card := by
    simpa using hperm.length_eq
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  cases he
  constructor
  · intro i hi
    have hi' := List.mem_of_mem_take (List.mem_toFinset.mp hi)
    have hi'' := List.mem_of_mem_drop hi'
    have hi''' := List.mem_of_mem_take hi''
    exact Finset.mem_toList.mp (hperm.mem_iff.mp hi''')
  · rw [block, List.toFinset_card_of_nodup hnodup.take.drop.take]
    simp only [List.length_take, List.length_drop]
    rw [hlen, Nat.min_eq_left hsize]
    apply Nat.min_eq_left
    have ha' := Finset.mem_Icc.mp ha
    have hstep : (a-1+1)*p.M ≤ p.m*p.M := Nat.mul_le_mul_right p.M (by omega)
    rw [Nat.add_mul, one_mul] at hstep
    omega

theorem block_ae_spec (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (hsize : p.m*p.M ≤ (eligibleRows p s v).card) (a : ℕ)
    (ha : a ∈ Finset.Icc 1 p.m) :
    ∀ᵐ L ∂listLaw p s v,
      block p a L ⊆ eligibleRows p s v ∧ (block p a L).card = p.M := by
  filter_upwards [listLaw_supported p s v] with L hL
  exact block_spec p s v hsize a ha L hL

end SFLean.Full.W.F2LTO015
