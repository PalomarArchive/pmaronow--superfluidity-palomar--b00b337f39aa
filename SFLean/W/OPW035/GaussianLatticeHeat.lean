module

public import SFLean.Full.Operators.Heat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped ENNReal BigOperators

namespace SFLean.Full.W.OPW035

lemma summable_nat_gaussian {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  apply Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos ha)
  intro n
  exact_mod_cast (show n ≤ n ^ 2 by nlinarith)

lemma summable_int_gaussian {a : ℝ} (ha : 0 < a) :
    Summable (fun z : ℤ => Real.exp (-a * (z : ℝ) ^ 2)) := by
  apply Summable.of_nat_of_neg
  · simpa using summable_nat_gaussian ha
  · simpa using summable_nat_gaussian ha

lemma summable_nat_sine_gaussian {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a * ((n : ℝ) + 1) ^ 2)) := by
  apply Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos ha)
  intro n
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [sq_nonneg (n : ℝ)]

/-- Enlarge each finite set of tuples to the product of its coordinate images. -/
lemma tsum_pi_prod_le {ι : Type*} {α : ι → Type*} [Fintype ι]
    (f : ∀ i, α i → ℝ≥0∞) :
    (∑' k : ∀ i, α i, ∏ i, f i (k i)) ≤ ∏ i, ∑' a, f i a := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let t : ∀ i, Finset (α i) := fun i => s.image (fun k => k i)
  calc
    (∑ k ∈ s, ∏ i, f i (k i)) ≤
        ∑ k ∈ Fintype.piFinset t, ∏ i, f i (k i) := by
      apply Finset.sum_le_sum_of_subset
      intro k hk
      exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    _ = ∏ i, ∑ a ∈ t i, f i a := (Finset.prod_univ_sum t f).symm
    _ ≤ ∏ i, ∑' a, f i a := Finset.prod_le_prod (fun i _ => ENNReal.sum_le_tsum (t i))

lemma tsum_pi_prod_ne_top {ι : Type*} {α : ι → Type*} [Fintype ι]
    (f : ∀ i, α i → ℝ≥0∞) (hf : ∀ i, (∑' a, f i a) ≠ ⊤) :
    (∑' k : ∀ i, α i, ∏ i, f i (k i)) ≠ ⊤ := by
  exact ne_top_of_le_ne_top (ENNReal.prod_ne_top (fun i _ => hf i)) (tsum_pi_prod_le f)

lemma ofReal_exp_neg_mul_sum {ι : Type*} [Fintype ι] (a : ℝ) (g : ι → ℝ) :
    ENNReal.ofReal (Real.exp (-a * ∑ i, g i)) =
      ∏ i, ENNReal.ofReal (Real.exp (-a * g i)) := by
  rw [Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]

lemma freeTorusHeat_ne_top (N : ℕ) (L : SFLean.Full.Operators.Length)
    {t : ℝ} (ht : 0 < t) : SFLean.Full.Operators.freeTorusHeat N L t ≠ ⊤ := by
  have ha : 0 < t * (2 * Real.pi / L.val) ^ 2 :=
    mul_pos ht (sq_pos_of_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) L.property))
  unfold SFLean.Full.Operators.freeTorusHeat SFLean.Full.Operators.freeTorusEnergy
  have he (k : SFLean.Full.Operators.Direction N → ℤ) :
      -t * ((2 * Real.pi / L.val) ^ 2 * ∑ p, (k p : ℝ) ^ 2) =
        -(t * (2 * Real.pi / L.val) ^ 2) * ∑ p, (k p : ℝ) ^ 2 := by ring
  simp_rw [he, ofReal_exp_neg_mul_sum]
  exact tsum_pi_prod_ne_top _ (fun _ => (summable_int_gaussian ha).tsum_ofReal_ne_top)

lemma freeCubeHeat_ne_top (N : ℕ) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    SFLean.Full.Operators.freeCubeHeat N R t ≠ ⊤ := by
  have ha : 0 < t * (Real.pi / (2 * R)) ^ 2 :=
    mul_pos ht (sq_pos_of_pos (div_pos Real.pi_pos (mul_pos (by norm_num) hR)))
  unfold SFLean.Full.Operators.freeCubeHeat SFLean.Full.Operators.freeCubeEnergy
  have he (k : SFLean.Full.Operators.Direction N → ℕ) :
      -t * ((Real.pi / (2 * R)) ^ 2 * ∑ p, ((k p : ℝ) + 1) ^ 2) =
        -(t * (Real.pi / (2 * R)) ^ 2) * ∑ p, ((k p : ℝ) + 1) ^ 2 := by ring
  simp_rw [he, ofReal_exp_neg_mul_sum]
  exact tsum_pi_prod_ne_top _ (fun _ => (summable_nat_sine_gaussian ha).tsum_ofReal_ne_top)

theorem GaussianLatticeHeatStatement_holds :
    SFLean.Full.Operators.GaussianLatticeHeatStatement := by
  constructor
  · intro N L t ht
    exact freeTorusHeat_ne_top N L ht
  · intro N R t hR ht
    exact freeCubeHeat_ne_top N hR ht

end SFLean.Full.W.OPW035
