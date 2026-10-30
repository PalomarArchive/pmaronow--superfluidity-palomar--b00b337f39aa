module

public import SFLean.W.AMM35.Partitions
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators

namespace SFLean.Full.W.AMM35

def partitionDenominator {J : ℕ} (p : Nat.Partition J) : ℕ :=
  p.parts.prod * ∏ i ∈ p.parts.toFinset, (p.parts.count i).factorial

theorem denominator_add_ones (l : Multiset ℕ) (h1 : 1 ∉ l) (c : ℕ) :
    (l + Multiset.replicate c 1).prod *
      (∏ i ∈ (l + Multiset.replicate c 1).toFinset,
        ((l + Multiset.replicate c 1).count i).factorial) =
      c.factorial * l.prod * ∏ i ∈ l.toFinset, (l.count i).factorial := by
  by_cases hc : c = 0
  · simp [hc]
  have hset : (l + Multiset.replicate c 1).toFinset = insert 1 l.toFinset := by
    ext i
    simp [hc, or_comm]
  have hcount : (l + Multiset.replicate c 1).count 1 = c := by
    simp [Multiset.count_eq_zero_of_notMem h1]
  have hprod : (∏ i ∈ l.toFinset,
      ((l + Multiset.replicate c 1).count i).factorial) =
      ∏ i ∈ l.toFinset, (l.count i).factorial := by
    apply Finset.prod_congr rfl
    intro i hi
    have hi1 : 1 ≠ i := fun h => h1 (h.symm ▸ Multiset.mem_toFinset.mp hi)
    simp [Multiset.count_replicate, hi1]
  rw [hset, Finset.prod_insert (by simpa using h1), hcount, hprod]
  simp only [Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one]
  ac_rfl

theorem partitionDenominator_perm {J : ℕ} (π : Equiv.Perm (Fin J)) :
    partitionDenominator (permPartition π) =
      (J - π.cycleType.sum).factorial * π.cycleType.prod *
        ∏ i ∈ π.cycleType.toFinset, (π.cycleType.count i).factorial := by
  have h1 : 1 ∉ π.cycleType := fun h => by
    have := Equiv.Perm.two_le_of_mem_cycleType h
    omega
  simpa only [partitionDenominator, permPartition, Equiv.Perm.sum_cycleType] using
    denominator_add_ones π.cycleType h1 (J - π.support.card)

theorem partitionDenominator_pos {J : ℕ} (p : Nat.Partition J) :
    0 < partitionDenominator p := by
  apply Nat.mul_pos
  · exact Multiset.prod_pos (fun _ hi => p.parts_pos hi)
  · exact Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

theorem partitionDenominator_eq_prod {J : ℕ} (p : Nat.Partition J) :
    partitionDenominator p = ∏ m : Fin J,
      (m.val + 1) ^ p.parts.count (m.val + 1) *
        (p.parts.count (m.val + 1)).factorial := by
  rw [Finset.prod_mul_distrib]
  have hw := partition_prod_counts p (fun i => i)
  simp only [Multiset.map_id'] at hw
  rw [partitionDenominator, ← hw, prod_lengths J (fun i => (p.parts.count i).factorial)]
  congr 1
  apply Finset.prod_subset
  · intro i hi
    have hp := Multiset.mem_toFinset.mp hi
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hp, p.le_of_mem_parts hp⟩
  · intro i _ hi
    simp [Multiset.count_eq_zero_of_notMem (by simpa using hi)]

theorem card_permPartition_mul {J : ℕ} (p : Nat.Partition J) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin J) => permPartition π = p)).card *
      partitionDenominator p = J.factorial := by
  obtain ⟨π, rfl⟩ := permPartition_surjective J p
  have hv : π.cycleType.sum ≤ Fintype.card (Fin J) ∧
      ∀ i ∈ π.cycleType, 2 ≤ i :=
    ⟨π.sum_cycleType_le, fun _ hi => Equiv.Perm.two_le_of_mem_cycleType hi⟩
  have hc := Equiv.Perm.card_of_cycleType_mul_eq (Fin J) π.cycleType
  rw [ite_eq_left hv] at hc
  simpa only [permPartition_eq_iff, partitionDenominator_perm, Fintype.card_fin] using hc

theorem sum_permPartition {R : Type*} [Semifield R] [CharZero R] (J : ℕ)
    (F : Nat.Partition J → R) :
    (J.factorial : R)⁻¹ * (∑ π : Equiv.Perm (Fin J), F (permPartition π)) =
      ∑ p : Nat.Partition J, F p / (partitionDenominator p : R) := by
  have hgroup : (∑ p : Nat.Partition J,
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin J) => permPartition π = p)).card : R) *
        F p) = ∑ π : Equiv.Perm (Fin J), F (permPartition π) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_fiberwise' Finset.univ (permPartition (J := J)) F
  rw [← hgroup, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hd : (partitionDenominator p : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (partitionDenominator_pos p).ne'
  have hf : (J.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero J)
  have hc :
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin J) => permPartition π = p)).card : R) *
        (partitionDenominator p : R) = (J.factorial : R) := by
    exact_mod_cast card_permPartition_mul p
  apply (eq_div_iff hd).mpr
  rw [mul_assoc, mul_assoc, mul_comm (F p), ← mul_assoc _ (partitionDenominator p : R), hc]
  simp [hf]

theorem weighted_cycle_index {R : Type*} [Semifield R] [CharZero R] (J : ℕ)
    (w : ℕ → R) :
    (J.factorial : R)⁻¹ *
        (∑ π : Equiv.Perm (Fin J), ((permPartition π).parts.map w).prod) =
      ∑ o : Fin J → Fin (J + 1),
        if (∑ m, (m.val + 1) * (o m).val) = J then
          ∏ m : Fin J, (w (m.val + 1) / (m.val + 1 : ℕ)) ^ (o m).val /
            ((o m).val.factorial : R) else 0 := by
  rw [sum_permPartition J (fun p => (p.parts.map w).prod)]
  rw [← sum_partitions_occupations J (fun o =>
    ∏ m : Fin J, (w (m.val + 1) / (m.val + 1 : ℕ)) ^ (o m).val /
      ((o m).val.factorial : R))]
  apply Finset.sum_congr rfl
  intro p _
  rw [partition_prod_counts, partitionDenominator_eq_prod]
  simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, partitionOccupation]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro m _
  simp only [div_pow, div_div]

end SFLean.Full.W.AMM35
