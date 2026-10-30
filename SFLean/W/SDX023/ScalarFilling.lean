module

public import SFLean.Full.Thermal.Sandwich.Gram
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace SFLean.Full.W.SDX023

open SFLean.Full.Thermal.Sandwich

theorem finite_energy_sublevel {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Hamiltonian H I)
    (hK : HeatRegular K) (c : ℝ) : {i | K.energy i ≤ c}.Finite := by
  have hs : Summable (fun i => Real.exp (-K.energy i)) := by
    simpa using hK.2 1 zero_lt_one
  have ht : ∀ᶠ i in Filter.cofinite, Real.exp (-K.energy i) < Real.exp (-c) :=
    hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-c)))
  have hf : {i | ¬ Real.exp (-K.energy i) < Real.exp (-c)}.Finite :=
    Filter.mem_cofinite.mp ht
  exact hf.subset (fun i hi => not_lt_of_ge (Real.exp_le_exp.mpr (neg_le_neg hi)))

theorem exists_min_outside {I : Type*} (E : I → ℝ)
    (hf : ∀ c, {i | E i ≤ c}.Finite) (s : Finset I) (j : I) (hj : j ∉ s) :
    ∃ m, m ∉ s ∧ ∀ i, i ∉ s → E m ≤ E i := by
  let t : Set I := {i | i ∉ s ∧ E i ≤ E j}
  have ht : t.Finite := (hf (E j)).subset (fun _ hi => hi.2)
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image t E ht ⟨j, hj, le_rfl⟩
  refine ⟨m, hm.1, fun i hi => ?_⟩
  by_cases he : E i ≤ E j
  · exact hmin i ⟨hi, he⟩
  · exact hm.2.trans (le_of_not_ge he)

theorem exists_outside_of_card_lt_mass {I : Type*} (w : I → ℝ) {k : ℕ}
    (hm : HasSum w (k : ℝ)) (hw : ∀ i, w i ≤ 1) (s : Finset I)
    (hs : s.card < k) : ∃ i, i ∉ s := by
  classical
  by_contra! h
  have he : (∑' i, w i) = ∑ i ∈ s, w i :=
    tsum_eq_sum (fun i hi => False.elim (hi (h i)))
  have hle : (k : ℝ) ≤ (s.card : ℝ) := by
    rw [← hm.tsum_eq, he]
    calc
      (∑ i ∈ s, w i) ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hw i)
      _ = (s.card : ℝ) := by simp
  exact (not_le_of_gt hs) (by exact_mod_cast hle)

theorem exists_lowest_finset {I : Type*} (E : I → ℝ)
    (hf : ∀ c, {i | E i ≤ c}.Finite) (k : ℕ) (w : I → ℝ)
    (hm : HasSum w (k : ℝ)) (hw : ∀ i, w i ≤ 1) :
    ∃ s : Finset I, s.card = k ∧ ∀ i ∈ s, ∀ j, j ∉ s → E i ≤ E j := by
  classical
  have aux : ∀ n, n ≤ k →
      ∃ s : Finset I, s.card = n ∧ ∀ i ∈ s, ∀ j, j ∉ s → E i ≤ E j := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨∅, by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨s, hcard, ho⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨j, hj⟩ := exists_outside_of_card_lt_mass w hm hw s
        (by rw [hcard]; exact Nat.lt_of_succ_le hn)
      obtain ⟨m, hm, hmin⟩ := exists_min_outside E hf s j hj
      refine ⟨insert m s, by simp [hm, hcard], ?_⟩
      intro i hi j hj
      have hj' : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hmin j hj'
      · exact ho i hi j hj'
  exact aux k le_rfl

theorem filling_le_at_threshold {I : Type*} (E w : I → ℝ) (k : ℕ) (s : Finset I)
    (hcard : s.card = k) (hw : ∀ i, w i ∈ Icc 0 1)
    (hm : HasSum w (k : ℝ)) (he : Summable (fun i => E i * w i))
    (c : ℝ) (hin : ∀ i ∈ s, E i ≤ c) (hout : ∀ i, i ∉ s → c ≤ E i) :
    (∑ i ∈ s, E i) ≤ ∑' i, E i * w i := by
  have hshift : HasSum (fun i => (E i - c) * w i)
      ((∑' i, E i * w i) - c * (k : ℝ)) :=
    (he.hasSum.sub (hm.mul_left c)).congr_fun (fun i => by ring)
  have hp : (∑ i ∈ s, (E i - c)) ≤ ∑ i ∈ s, (E i - c) * w i := by
    apply Finset.sum_le_sum
    intro i hi
    nlinarith [mul_nonneg (sub_nonneg.mpr (hin i hi)) (sub_nonneg.mpr (hw i).2)]
  have hle := hshift.summable.sum_le_tsum s
    (fun i hi => mul_nonneg (sub_nonneg.mpr (hout i hi)) (hw i).1)
  have hid : (∑ i ∈ s, (E i - c)) = (∑ i ∈ s, E i) - c * (k : ℝ) := by
    simp [Finset.sum_sub_distrib, hcard, mul_comm]
  rw [hid] at hp
  rw [hshift.tsum_eq] at hle
  linarith

theorem lowestEnergySum_le_finset {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Hamiltonian H I) {k : ℕ}
    (s : Finset I) (hcard : s.card = k) (hB : ∃ B : ℝ, ∀ i, B ≤ K.energy i) :
    lowestEnergySum K k ≤ ∑ i ∈ s, K.energy i := by
  classical
  obtain ⟨B, hB⟩ := hB
  have hb : BddBelow {r : ℝ | ∃ j : Fin k ↪ I, r = ∑ i, K.energy (j i)} := by
    refine ⟨(k : ℝ) * B, ?_⟩
    rintro r ⟨j, rfl⟩
    calc
      (k : ℝ) * B = ∑ _i : Fin k, B := by simp
      _ ≤ ∑ i, K.energy (j i) := Finset.sum_le_sum (fun i _ => hB (j i))
  let e : Fin k ≃ s := (s.equivFinOfCardEq hcard).symm
  let j : Fin k ↪ I := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hsum : (∑ i, K.energy (j i)) = ∑ i ∈ s, K.energy i := by
    change (∑ i, K.energy (e i : I)) = _
    simpa only [Finset.sum_coe_sort] using e.sum_comp (fun i : s => K.energy i)
  exact csInf_le hb ⟨j, hsum.symm⟩

theorem ScalarFillingStatement_holds {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Hamiltonian H I) :
    SFLean.Full.Thermal.Sandwich.ScalarFillingStatement K := by
  classical
  intro hK k w hw hm he
  obtain ⟨s, hcard, ho⟩ := exists_lowest_finset K.energy
    (finite_energy_sublevel K hK) k w hm (fun i => (hw i).2)
  refine (lowestEnergySum_le_finset K s hcard hK.1).trans ?_
  by_cases hs : s.Nonempty
  · obtain ⟨m, hmem, hmax⟩ := s.exists_max_image K.energy hs
    exact filling_le_at_threshold K.energy w k s hcard hw hm he
      (K.energy m) hmax (fun i hi => ho m hmem i hi)
  · obtain ⟨B, hB⟩ := hK.1
    exact filling_le_at_threshold K.energy w k s hcard hw hm he B
      (fun i hi => False.elim (hs ⟨i, hi⟩)) (fun i _ => hB i)

end SFLean.Full.W.SDX023
