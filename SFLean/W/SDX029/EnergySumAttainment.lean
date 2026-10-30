module

public import SFLean.Full.Thermal.Sandwich.Majorization
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

/-! Attainment of the lowest finite spectral energy sum. -/

noncomputable section

open Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SDX029

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Heat summability makes every bounded energy sublevel finite. -/
theorem finite_energy_sublevel (K : Hamiltonian H I) (hK : HeatRegular K) (r : ℝ) :
    {i : I | K.energy i ≤ r}.Finite := by
  have hs : Summable (fun i => Real.exp (-K.energy i)) := by
    simpa only [neg_one_mul] using hK.2 1 zero_lt_one
  have hf := ENNReal.finite_const_le_of_tsum_ne_top hs.tsum_ofReal_ne_top
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos (-r)))
  refine hf.subset ?_
  intro i hi
  exact ENNReal.ofReal_le_ofReal ((Real.exp_le_exp).mpr (neg_le_neg hi))

/-- A lower energy bound confines all selections below a fixed total to a finite set. -/
theorem finite_energy_selection_sublevel (K : Hamiltonian H I) (hK : HeatRegular K)
    (k : ℕ) (r : ℝ) :
    {j : Fin k ↪ I | (∑ i, K.energy (j i)) ≤ r}.Finite := by
  classical
  obtain ⟨B, hB⟩ := hK.1
  have hf : {f : Fin k → I | ∀ i, K.energy (f i) ≤ r - (k : ℝ) * B + B}.Finite :=
    Set.Finite.pi' (fun _ => finite_energy_sublevel K hK _)
  have hp := hf.preimage (f := fun j : Fin k ↪ I => (j : Fin k → I))
    Function.Embedding.coe_injective.injOn
  refine hp.subset ?_
  intro j hj i
  change (∑ a, K.energy (j a)) ≤ r at hj
  change K.energy (j i) ≤ r - (k : ℝ) * B + B
  have hi := Finset.single_le_sum (f := fun a : Fin k => K.energy (j a) - B)
    (fun a _ => sub_nonneg.mpr (hB (j a))) (Finset.mem_univ i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hi
  linarith

/-- Minimize over the finite sublevel containing any given spectral selection. -/
theorem EnergySumAttainmentStatement_holds (K : Hamiltonian H I) :
    SFLean.Full.Thermal.Sandwich.EnergySumAttainmentStatement K := by
  intro hK k ⟨j₀⟩
  let s : Set (Fin k ↪ I) := {j | (∑ i, K.energy (j i)) ≤ ∑ i, K.energy (j₀ i)}
  have hs : s.Nonempty := ⟨j₀, show (∑ i, K.energy (j₀ i)) ≤ ∑ i, K.energy (j₀ i)
    from le_rfl⟩
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image s (fun j => ∑ i, K.energy (j i))
    (finite_energy_selection_sublevel K hK k _) hs
  change (∑ i, K.energy (j i)) ≤ ∑ i, K.energy (j₀ i) at hj
  have hle : ∀ l : Fin k ↪ I, (∑ i, K.energy (j i)) ≤ ∑ i, K.energy (l i) := by
    intro l
    by_cases hl : (∑ i, K.energy (l i)) ≤ ∑ i, K.energy (j₀ i)
    · exact hmin l hl
    · exact hj.trans (le_of_not_ge hl)
  have hleast : IsLeast {r : ℝ | ∃ l : Fin k ↪ I, r = ∑ i, K.energy (l i)}
      (∑ i, K.energy (j i)) := by
    refine ⟨⟨j, rfl⟩, ?_⟩
    rintro r ⟨l, rfl⟩
    exact hle l
  exact ⟨j, hleast.csInf_eq.symm⟩

end SFLean.Full.W.SDX029
