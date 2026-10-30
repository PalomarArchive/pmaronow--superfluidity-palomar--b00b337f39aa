module

public import Mathlib.GroupTheory.Perm.Centralizer

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators

namespace SFLean.Full.W.AMM35

theorem prod_lengths {M : Type*} [CommMonoid M] (J : ℕ) (f : ℕ → M) :
    (∏ m : Fin J, f (m.val + 1)) = ∏ i ∈ Finset.Icc 1 J, f i := by
  refine Finset.prod_bij (fun m _ => m.val + 1) ?_ ?_ ?_ ?_
  · intro m _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro m _ k _ h
    exact Fin.ext (by omega)
  · intro i hi
    have h := Finset.mem_Icc.mp hi
    refine ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    change i - 1 + 1 = i
    omega
  · intro m _
    rfl

theorem sum_lengths {M : Type*} [AddCommMonoid M] (J : ℕ) (f : ℕ → M) :
    (∑ m : Fin J, f (m.val + 1)) = ∑ i ∈ Finset.Icc 1 J, f i := by
  refine Finset.sum_bij (fun m _ => m.val + 1) ?_ ?_ ?_ ?_
  · intro m _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro m _ k _ h
    exact Fin.ext (by omega)
  · intro i hi
    have h := Finset.mem_Icc.mp hi
    refine ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    change i - 1 + 1 = i
    omega
  · intro m _
    rfl

theorem partition_prod_counts {M : Type*} [CommMonoid M] {J : ℕ}
    (p : Nat.Partition J) (w : ℕ → M) :
    (p.parts.map w).prod = ∏ m : Fin J, w (m.val + 1) ^ p.parts.count (m.val + 1) := by
  rw [prod_lengths J (fun i => w i ^ p.parts.count i), Finset.prod_multiset_map_count]
  apply Finset.prod_subset
  · intro i hi
    have hp := Multiset.mem_toFinset.mp hi
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hp, p.le_of_mem_parts hp⟩
  · intro i _ hi
    simp [Multiset.count_eq_zero_of_notMem (by simpa using hi)]

theorem partition_sum_counts {J : ℕ} (p : Nat.Partition J) :
    (∑ m : Fin J, (m.val + 1) * p.parts.count (m.val + 1)) = J := by
  rw [sum_lengths J (fun i => i * p.parts.count i)]
  calc
    _ = ∑ i ∈ p.parts.toFinset, i * p.parts.count i := by
      symm
      apply Finset.sum_subset
      · intro i hi
        have hp := Multiset.mem_toFinset.mp hi
        exact Finset.mem_Icc.mpr ⟨p.parts_pos hp, p.le_of_mem_parts hp⟩
      · intro i _ hi
        simp [Multiset.count_eq_zero_of_notMem (by simpa using hi)]
    _ = J := by
      simpa [mul_comm] using (Finset.sum_multiset_count p.parts).symm.trans p.parts_sum

def occupationParts {J : ℕ} (o : Fin J → Fin (J + 1)) : Multiset ℕ :=
  ∑ m : Fin J, Multiset.replicate (o m).val (m.val + 1)

theorem count_finset_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (f : ι → Multiset α) (a : α) :
    (∑ i ∈ s, f i).count a = ∑ i ∈ s, (f i).count a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, Multiset.count_add, ih]

theorem occupationParts_count {J : ℕ} (o : Fin J → Fin (J + 1)) (m : Fin J) :
    (occupationParts o).count (m.val + 1) = (o m).val := by
  simp [occupationParts, count_finset_sum, Multiset.count_replicate,
    ← Fin.ext_iff]

theorem occupationParts_sum {J : ℕ} (o : Fin J → Fin (J + 1)) :
    (occupationParts o).sum = ∑ m : Fin J, (m.val + 1) * (o m).val := by
  simp [occupationParts, Multiset.sum_sum, Multiset.sum_replicate, mul_comm]

theorem occupationParts_pos {J : ℕ} (o : Fin J → Fin (J + 1))
    {i : ℕ} (hi : i ∈ occupationParts o) : 0 < i := by
  simp only [occupationParts, Multiset.mem_sum] at hi
  obtain ⟨m, _, hm⟩ := hi
  have := Multiset.eq_of_mem_replicate hm
  omega

def occupationPartition {J : ℕ} (o : Fin J → Fin (J + 1))
    (ho : ∑ m : Fin J, (m.val + 1) * (o m).val = J) : Nat.Partition J where
  parts := occupationParts o
  parts_pos := occupationParts_pos o
  parts_sum := (occupationParts_sum o).trans ho

def partitionOccupation {J : ℕ} (p : Nat.Partition J) : Fin J → Fin (J + 1) :=
  fun m => ⟨p.parts.count (m.val + 1), by
    have h := Finset.single_le_sum (f := fun k : Fin J =>
      (k.val + 1) * p.parts.count (k.val + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    rw [partition_sum_counts] at h
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h)⟩

theorem partitionOccupation_valid {J : ℕ} (p : Nat.Partition J) :
    (∑ m : Fin J, (m.val + 1) * (partitionOccupation p m).val) = J :=
  partition_sum_counts p

theorem partitionOccupation_injective {J : ℕ} :
    Function.Injective (partitionOccupation (J := J)) := by
  intro p q h
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro i
  by_cases hi : 0 < i ∧ i ≤ J
  · let m : Fin J := ⟨i - 1, by omega⟩
    have hm : m.val + 1 = i := by dsimp [m]; omega
    have he := congrArg (fun o => (o m).val) h
    simpa only [partitionOccupation, hm] using he
  · have hp : i ∉ p.parts := fun hp => hi ⟨p.parts_pos hp, p.le_of_mem_parts hp⟩
    have hq : i ∉ q.parts := fun hq => hi ⟨q.parts_pos hq, q.le_of_mem_parts hq⟩
    simp [Multiset.count_eq_zero_of_notMem hp, Multiset.count_eq_zero_of_notMem hq]

def partitionOccupationEquiv (J : ℕ) : Nat.Partition J ≃
    {o : Fin J → Fin (J + 1) // ∑ m, (m.val + 1) * (o m).val = J} where
  toFun p := ⟨partitionOccupation p, partitionOccupation_valid p⟩
  invFun o := occupationPartition o.val o.property
  left_inv p := by
    apply partitionOccupation_injective
    funext m
    apply Fin.ext
    exact occupationParts_count _ m
  right_inv o := by
    apply Subtype.ext
    funext m
    apply Fin.ext
    exact occupationParts_count _ m

theorem sum_partitions_occupations {M : Type*} [AddCommMonoid M] (J : ℕ)
    (F : (Fin J → Fin (J + 1)) → M) :
    (∑ p : Nat.Partition J, F (partitionOccupation p)) =
      ∑ o : Fin J → Fin (J + 1),
        if (∑ m, (m.val + 1) * (o m).val) = J then F o else 0 := by
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun o : Fin J → Fin (J + 1) =>
    ∑ m, (m.val + 1) * (o m).val = J) (Finset.univ.filter
    (fun o : Fin J → Fin (J + 1) => ∑ m, (m.val + 1) * (o m).val = J))
    (fun _ => by simp)]
  exact Fintype.sum_equiv (partitionOccupationEquiv J) _ _ (fun _ => rfl)

theorem partition_split {J : ℕ} (p : Nat.Partition J) :
    p.parts = p.parts.filter (2 ≤ ·) + Multiset.replicate (p.parts.count 1) 1 := by
  conv_lhs => rw [← Multiset.filter_add_not (2 ≤ ·) p.parts]
  congr 1
  rw [← Multiset.filter_eq' p.parts 1]
  apply Multiset.filter_congr
  intro i hi
  have hp := p.parts_pos hi
  omega

def permPartition {J : ℕ} (π : Equiv.Perm (Fin J)) : Nat.Partition J where
  parts := π.cycleType + Multiset.replicate (J - π.support.card) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact lt_of_lt_of_le (by decide : 0 < 2) (Equiv.Perm.two_le_of_mem_cycleType hi)
    · have := Multiset.eq_of_mem_replicate hi
      omega
  parts_sum := by
    have h : π.support.card ≤ J := by simpa using π.support.card_le_univ
    simp only [Multiset.sum_add, Equiv.Perm.sum_cycleType,
      Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

theorem permPartition_filter {J : ℕ} (π : Equiv.Perm (Fin J)) :
    (permPartition π).parts.filter (2 ≤ ·) = π.cycleType := by
  simp only [permPartition, Multiset.filter_add]
  rw [Multiset.filter_eq_self.mpr (fun _ => Equiv.Perm.two_le_of_mem_cycleType)]
  have h : (Multiset.replicate (J - π.support.card) 1).filter (2 ≤ ·) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro i hi
    have := Multiset.eq_of_mem_replicate hi
    omega
  rw [h, add_zero]

theorem permPartition_count_one {J : ℕ} (π : Equiv.Perm (Fin J)) :
    (permPartition π).parts.count 1 = J - π.support.card := by
  have h : 1 ∉ π.cycleType := fun h => by
    have := Equiv.Perm.two_le_of_mem_cycleType h
    omega
  simp [permPartition, Multiset.count_eq_zero_of_notMem h]

theorem permPartition_eq_iff {J : ℕ} (π τ : Equiv.Perm (Fin J)) :
    permPartition π = permPartition τ ↔ π.cycleType = τ.cycleType := by
  constructor
  · intro h
    simpa only [permPartition_filter] using
      congrArg (fun p : Nat.Partition J => p.parts.filter (2 ≤ ·)) h
  · intro h
    apply Nat.Partition.ext
    have hs : π.support.card = τ.support.card := by
      rw [← π.sum_cycleType, ← τ.sum_cycleType, h]
    simp only [permPartition, h, hs]

theorem permPartition_surjective (J : ℕ) :
    Function.Surjective (permPartition (J := J)) := by
  intro p
  have hs := congrArg Multiset.sum (partition_split p)
  simp only [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
    mul_one] at hs
  obtain ⟨π, hπ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin J)).mpr
    (show (p.parts.filter (2 ≤ ·)).sum ≤ Fintype.card (Fin J) ∧
      ∀ i ∈ p.parts.filter (2 ≤ ·), 2 ≤ i from
      ⟨by simp only [Fintype.card_fin]; omega,
        fun _ hi => (Multiset.mem_filter.mp hi).2⟩)
  refine ⟨π, Nat.Partition.ext ?_⟩
  have hfix : J - π.support.card = p.parts.count 1 := by
    have ht := congrArg Multiset.sum hπ
    rw [π.sum_cycleType] at ht
    omega
  change π.cycleType + Multiset.replicate (J - π.support.card) 1 = p.parts
  rw [hπ, hfix, ← partition_split p]

end SFLean.Full.W.AMM35
