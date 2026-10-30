module

public import SFLean.Full.Entropy.Mixture
public import SFLean.Full.Entropy.Vendor.PartialTrace

@[expose] public section

namespace SFLean.Full.W.ENW013
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix SFLean.Full.Entropy Vendor.QuantumSSA

variable {d I : Type*} [Fintype d] [DecidableEq d] [Fintype I] [DecidableEq I]

theorem block_posDef (R : I → Matrix d d ℂ) (hR : ∀ i, (R i).PosDef) :
    (Matrix.blockDiagonal R).PosDef := by
  have hs : (Matrix.blockDiagonal R).PosSemidef := by
    have heq : (Matrix.blockDiagonal (fun i => CFC.sqrt (R i))).conjTranspose *
        Matrix.blockDiagonal (fun i => CFC.sqrt (R i)) = Matrix.blockDiagonal R := by
      rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
      congr 1
      funext i
      rw [(sqrt_posDef (hR i)).isHermitian, sqrt_square (hR i)]
    rw [← heq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  apply hs.posDef_iff_isUnit.mpr
  exact (Matrix.blockDiagonalRingHom d I ℂ).isUnit_map
    (Pi.isUnit_iff.mpr (fun i => (hR i).isUnit))

theorem block_mul_ins (R : I → Matrix d d ℂ) (i : I) :
    Matrix.blockDiagonal R * insR (m := d) i = insR (m := d) i * R i := by
  ext ⟨x,j⟩ y
  by_cases hij : j = i
  · subst j
    simp [Matrix.mul_apply, Matrix.blockDiagonal_apply, insR, Fintype.sum_prod_type]
  · simp [Matrix.mul_apply, Matrix.blockDiagonal_apply, insR, Fintype.sum_prod_type, hij]

theorem log_block (R : I → Matrix d d ℂ) (hR : ∀ i, (R i).PosDef) :
    CFC.log (Matrix.blockDiagonal R) = Matrix.blockDiagonal (fun i => CFC.log (R i)) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  have h := cfc_intertwine (block_posDef R hR).isHermitian (hR j).isHermitian
    (insR (m := d) j) (block_mul_ins R j) Real.log
  have hh := congrArg (fun M : Matrix (d × I) d ℂ => M (x,i) y) h
  by_cases hij : i = j
  · subst j
    simpa [CFC.log, Matrix.mul_apply, insR, Fintype.sum_prod_type,
      Matrix.blockDiagonal_apply] using hh
  · simpa [CFC.log, Matrix.mul_apply, insR, Fintype.sum_prod_type,
      Matrix.blockDiagonal_apply, hij, Ne.symm hij] using hh

theorem ptr_block (R : I → Matrix d d ℂ) :
    ptrR (Matrix.blockDiagonal R) = ∑ i, R i := by
  ext x y
  simp [ptrR, Matrix.blockDiagonal_apply, Matrix.sum_apply]

theorem weighted_log_difference (R : Matrix d d ℂ) (hR : R.PosDef)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    CFC.log (p • R) - CFC.log (q • R) = (Real.log p - Real.log q) • 1 := by
  rw [CFC.log_smul' R hp hR.isStrictlyPositive,
    CFC.log_smul' R hq hR.isStrictlyPositive, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  module

theorem weighted_relative_trace (R : Matrix d d ℂ) (hR : R.PosDef)
    (htr : R.trace.re = 1) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ((p • R) * (CFC.log (p • R) - CFC.log (q • R))).trace.re =
      p * Real.log (p / q) := by
  rw [weighted_log_difference R hR hp hq]
  simp [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Complex.mul_re, htr,
    Real.log_div (ne_of_gt hp) (ne_of_gt hq)]
  ring

theorem positive_mixture_dpi [Nonempty I] (R : I → Matrix d d ℂ)
    (hR : ∀ i, (R i).PosDef ∧ (R i).trace.re = 1)
    (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ((∑ i, p i • R i) * (CFC.log (∑ i, p i • R i) -
      CFC.log (∑ i, q i • R i))).trace.re ≤ ∑ i, p i * Real.log (p i / q i) := by
  let A := Matrix.blockDiagonal (fun i => p i • R i)
  let B := Matrix.blockDiagonal (fun i => q i • R i)
  have hA : A.PosDef := block_posDef _ (fun i => (hR i).1.smul (hp i))
  have hB : B.PosDef := block_posDef _ (fun i => (hR i).1.smul (hq i))
  have ha : (∑ i, p i • R i).PosDef :=
    Matrix.posDef_sum Finset.univ_nonempty (fun i _ => (hR i).1.smul (hp i))
  have hb : (∑ i, q i • R i).PosDef :=
    Matrix.posDef_sum Finset.univ_nonempty (fun i _ => (hR i).1.smul (hq i))
  have h := relative_entropy_mono_posDef (tensorLeftHom (m := d) (n := I)) hA hB ha hb
    (fun X => (ptrR_dual A X).trans (by simp only [A, ptr_block]))
    (fun X => (ptrR_dual B X).trans (by simp only [B, ptr_block]))
  apply h.trans_eq
  dsimp [A, B]
  rw [log_block _ (fun i => (hR i).1.smul (hp i)),
    log_block _ (fun i => (hR i).1.smul (hq i)), ← Matrix.blockDiagonal_sub,
    ← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact weighted_relative_trace (R i) (hR i).1 (hR i).2 (hp i) (hq i)

end
end SFLean.Full.W.ENW013
