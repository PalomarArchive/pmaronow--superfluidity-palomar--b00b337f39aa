module

public import SFLean.Full.Entropy.SSA

@[expose] public section

namespace SFLean.Full.Fix2.ENT
noncomputable section
open SFLean.Full.Entropy
open scoped BigOperators ComplexOrder MatrixOrder

def FiniteMatrixSpectrumStatementV2 (d : Type*) [Fintype d] [DecidableEq d] : Prop :=
  FiniteMatrixSpectrumStatement d

/-- Mathlib's ordered Hermitian eigenvalues give the finite spectrum needed by the cutoffs. -/
theorem finite_matrix_spectrum_v2 (d : Type*) [Fintype d] [DecidableEq d] :
    FiniteMatrixSpectrumStatementV2 d := by
  intro M hM htr
  let hH := hM.isHermitian
  let e : Fin (Fintype.card d) ≃ d := Fintype.equivOfCardEq (Fintype.card_fin _)
  let p : ℕ → ℝ := fun i =>
    if h : i < Fintype.card d then hH.eigenvalues (e ⟨i,h⟩) else 0
  have hnonneg (i : ℕ) : 0 ≤ p i := by
    dsimp [p]
    split
    · exact hM.eigenvalues_nonneg _
    · exact le_rfl
  have hanti : Antitone p := by
    intro i j hij
    by_cases hj : j < Fintype.card d
    · have hi : i < Fintype.card d := lt_of_le_of_lt hij hj
      simp only [p, dif_pos hi, dif_pos hj]
      simpa only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] using
        hH.eigenvalues₀_antitone (show (⟨i,hi⟩ : Fin (Fintype.card d)) ≤ ⟨j,hj⟩ from hij)
    · simpa only [p, dif_neg hj] using hnonneg i
  have hsum : ∑ j, hH.eigenvalues j = M.trace.re := by
    simpa using (congrArg Complex.re hH.trace_eq_sum_eigenvalues).symm
  have hle (j : d) : hH.eigenvalues j ≤ 1 := by
    apply le_trans _ htr
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => hM.eigenvalues_nonneg i) (Finset.mem_univ j)
  have hbound (i : ℕ) : p i ∈ Set.Icc 0 1 := by
    refine ⟨hnonneg i, ?_⟩
    dsimp [p]
    split
    · exact hle _
    · norm_num
  refine ⟨p, hH, e, hanti, hbound, fun _ => rfl, ?_⟩
  have hent : matrixEntropy M = ∑ j, Real.negMulLog (hH.eigenvalues j) := by
    simp only [matrixEntropy, Vendor.QuantumSSA.trace_cfc M hH, Complex.re_sum,
      Complex.ofReal_re]
  have hfinite : HasSum (fun i => Real.negMulLog (p i))
      (∑ i ∈ Finset.range (Fintype.card d), Real.negMulLog (p i)) :=
    hasSum_sum_of_ne_finset_zero (by
      intro i hi
      have hi' : ¬ i < Fintype.card d := by simpa only [Finset.mem_range] using hi
      simp only [p, dif_neg hi', Real.negMulLog_zero])
  convert hfinite using 1
  rw [hent, ← Fin.sum_univ_eq_sum_range]
  simpa only [p, dif_pos (Fin.isLt _)] using
    (e.sum_comp (fun j => Real.negMulLog (hH.eigenvalues j))).symm

end
end SFLean.Full.Fix2.ENT
