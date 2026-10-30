module

public import SFLean.W.CYW003.Coding
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

noncomputable section

open scoped ENNReal BigOperators
open Classical

namespace SFLean.Full.W.CYW003

open SFLean.Full.Cycles

local instance markedCycleFintype (N m : ℕ) : Fintype (MarkedCycle N m) :=
  inferInstanceAs (Fintype {p : Equiv.Perm (Fin N) × Fin N //
    p.2 ∈ roots p.1 ∧ cycleLength p.1 p.2 = m})

local instance cycleDataFintype (N m : ℕ) : Fintype (CycleData N m) :=
  inferInstanceAs (Fintype ({S : Finset (Fin N) // S.card = m} ×
    (Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (N - m)))))

theorem cycle_length_bounds {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    cycleLength π i ∈ Finset.Icc 1 N := by
  apply Finset.mem_Icc.mpr
  constructor
  · exact Finset.card_pos.mpr ⟨i, by simp [orbit, Equiv.Perm.SameCycle.refl]⟩
  · exact (Finset.card_le_univ (orbit π i)).trans_eq (Fintype.card_fin N)

theorem marked_sum_eq_filtered (N m : ℕ)
    (R : ∀ k : ℕ, Equiv.Perm (Fin (N - k)) → ℝ≥0∞) :
    (∑ p : MarkedCycle N m, R m (remainderPermutation p)) =
      ∑ π : Equiv.Perm (Fin N),
        ∑ i ∈ (roots π).filter (fun i => cycleLength π i = m),
          R (cycleLength π i) (complementPermutation π i) := by
  classical
  let f : Equiv.Perm (Fin N) × Fin N → ℝ≥0∞ :=
    fun p => R (cycleLength p.1 p.2) (complementPermutation p.1 p.2)
  have hw (p : MarkedCycle N m) : R m (remainderPermutation p) = f p.val := by
    rcases p with ⟨⟨π, i⟩, hi, hlen⟩
    subst m
    rfl
  simp_rw [hw]
  change (∑ p : {p : Equiv.Perm (Fin N) × Fin N //
    p.2 ∈ roots p.1 ∧ cycleLength p.1 p.2 = m}, f p.val) = _
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun p : Equiv.Perm (Fin N) × Fin N =>
      p.2 ∈ roots p.1 ∧ cycleLength p.1 p.2 = m)) (by simp) f]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro π hπ
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext i
    simp
  · intro i hi
    rfl

theorem cycle_data_weight_sum (N m : ℕ) (R : Equiv.Perm (Fin (N - m)) → ℝ≥0∞) :
    (∑ c : CycleData N m, R c.2.2) =
      (N.choose m * (m - 1).factorial : ℕ) * ∑ ρ, R ρ := by
  change (∑ c : {S : Finset (Fin N) // S.card = m} ×
    (Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (N - m))), R c.2.2) = _
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, mul_assoc]

theorem MarkedWeightSumStatement_holds : SFLean.Full.Cycles.MarkedWeightSumStatement := by
  classical
  intro hcode hsupport horbit hroot hcoding N R
  calc
    (∑ π : Equiv.Perm (Fin N), ∑ i ∈ roots π,
        R (cycleLength π i) (complementPermutation π i)) =
        ∑ π : Equiv.Perm (Fin N), ∑ m ∈ Finset.Icc 1 N,
          ∑ i ∈ (roots π).filter (fun i => cycleLength π i = m),
            R (cycleLength π i) (complementPermutation π i) := by
      apply Finset.sum_congr rfl
      intro π hπ
      exact (Finset.sum_fiberwise_of_maps_to
        (fun i _ => cycle_length_bounds π i)
        (fun i => R (cycleLength π i) (complementPermutation π i))).symm
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ π : Equiv.Perm (Fin N),
          ∑ i ∈ (roots π).filter (fun i => cycleLength π i = m),
            R (cycleLength π i) (complementPermutation π i) := Finset.sum_comm
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ p : MarkedCycle N m,
          R m (remainderPermutation p) := by
      apply Finset.sum_congr rfl
      intro m hm
      exact (marked_sum_eq_filtered N m R).symm
    _ = ∑ m ∈ Finset.Icc 1 N,
          (N.choose m * (m - 1).factorial : ℕ) *
            ∑ ρ : Equiv.Perm (Fin (N - m)), R m ρ := by
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨e, he⟩ := hcoding hcode hsupport horbit hroot N m
        (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
      calc
        _ = ∑ c : CycleData N m, R m c.2.2 :=
          Fintype.sum_equiv e _ _ (fun p => congrArg (R m) (he p).symm)
        _ = _ := cycle_data_weight_sum N m (R m)

end SFLean.Full.W.CYW003
