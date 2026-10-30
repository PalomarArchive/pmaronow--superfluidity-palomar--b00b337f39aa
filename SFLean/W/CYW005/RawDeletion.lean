module

public import SFLean.Full.Cycles.DeletionNodes
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CYW005
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem RawDeletionBoundStatement_holds : RawDeletionBoundStatement := by
  intro hsupport hequiv horbit hroot hcode hweight hfactor hpart hdomain hkernel
    N L a β F hbound
  let I : ℕ → ℝ≥0∞ := fun m =>
    ∫⁻ γ, F m γ ∂(if hm : 0 < m then loopBridge L (multipleDuration m hm β) else 0)
  have hI (π : Equiv.Perm (Fin N)) (i : Fin N) :
      I (cycleLength π i) =
        ∫⁻ γ, F (cycleLength π i) γ
          ∂loopBridge L (multipleDuration (cycleLength π i) (cycle_length_pos π i) β) := by
    simp only [I, dite_eq_left (cycle_length_pos π i)]
  calc
    _ ≤ (N.factorial : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm (Fin N), ∑ i ∈ roots π,
          I (cycleLength π i) *
            survivingPermutationLaw (N - cycleLength π i) L a β
              (complementPermutation π i) univ := by
      apply mul_le_mul' le_rfl
      apply Finset.sum_le_sum
      intro π _
      apply Finset.sum_le_sum
      intro i hi
      rw [hI]
      exact hbound π i hi
    _ = (N.factorial : ℝ≥0∞)⁻¹ *
        ∑ m ∈ Finset.Icc 1 N,
          (N.choose m * (m - 1).factorial : ℕ) *
            ∑ ρ : Equiv.Perm (Fin (N - m)),
              I m * survivingPermutationLaw (N - m) L a β ρ univ := by
      rw [hweight hsupport hequiv horbit hroot hcode N
        (fun m ρ => I m * survivingPermutationLaw (N - m) L a β ρ univ)]
    _ = ∑ m ∈ Finset.Icc 1 N, ((m : ℝ≥0∞)⁻¹ * partition (N - m) L a β) * I m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hm' := Finset.mem_Icc.mp hm
      rw [← Finset.mul_sum, hpart hdomain hkernel (N - m) L a β]
      calc
        _ = ((N.factorial : ℝ≥0∞)⁻¹ *
            (N.choose m * (m - 1).factorial : ℕ) * ((N - m).factorial : ℝ≥0∞)) *
              partition (N - m) L a β * I m := by ac_rfl
        _ = _ := by rw [hfactor N m hm'.1 hm'.2]

end SFLean.Full.W.CYW005
