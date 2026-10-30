module

public import SFLean.Full.Thermal.Sandwich.Gram
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder
namespace SFLean.Full.W.SDX019

theorem det_rows {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    A.det = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem prod_updateRow {n : Type*} [Fintype n] [DecidableEq n]
    (A D : Matrix n n ℂ) (i : n) (σ : Equiv.Perm n) :
    (∏ j, (A.updateRow i (D i)) j (σ j)) =
      (∏ j ∈ Finset.univ.erase i, A j (σ j)) * D i (σ i) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [Matrix.updateRow_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]

theorem det_updateRow_inverse {n : Type*} [Fintype n] [DecidableEq n]
    (A D : Matrix n n ℂ) (hA : IsUnit A.det) (i : n) :
    (A.updateRow i (D i)).det = (D * A⁻¹) i i * A.det := by
  have hrow : D i = ∑ j, (D * A⁻¹) i j • A j := by
    have hmul := Matrix.nonsing_inv_mul_cancel_right A D hA
    apply funext
    intro j
    simpa only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (congr_fun (congr_fun hmul i) j).symm
  rw [hrow, Matrix.det_updateRow_sum, smul_eq_mul]

theorem hasDerivAt_det_rows {n : Type*} [Fintype n] [DecidableEq n]
    (G : ℝ → Matrix n n ℂ) (D : Matrix n n ℂ) (s : ℝ)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (D i j) s) :
    HasDerivAt (fun t => (G t).det)
      (∑ i, ((G s).updateRow i (D i)).det) s := by
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm n)))
    (fun (σ : Equiv.Perm n) _ =>
      (HasDerivAt.finsetProd (u := (Finset.univ : Finset n))
        (fun (i : n) _ => hG i (σ i))).const_mul
        (((Equiv.Perm.sign σ : ℤ) : ℂ)))
  convert hd using 1
  · funext t
    simpa only [Finset.prod_apply] using det_rows (G t)
  · simp_rw [det_rows, prod_updateRow, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm

theorem hasDerivAt_det_inverse_trace {n : Type*} [Fintype n] [DecidableEq n]
    (G : ℝ → Matrix n n ℂ) (D : Matrix n n ℂ) (s : ℝ)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (D i j) s)
    (hA : IsUnit (G s).det) :
    HasDerivAt (fun t => (G t).det) ((G s).det * ((G s)⁻¹ * D).trace) s := by
  have hd := hasDerivAt_det_rows G D s hG
  have hsum : (∑ i, ((G s).updateRow i (D i)).det) =
      (G s).det * ((G s)⁻¹ * D).trace := by
    simp_rw [det_updateRow_inverse (G s) D hA]
    rw [← Finset.sum_mul]
    change (D * (G s)⁻¹).trace * (G s).det = _
    rw [Matrix.trace_mul_comm, mul_comm]
  rw [hsum] at hd
  exact hd

theorem GramLogDifferentiationStatement_holds :
    SFLean.Full.Thermal.Sandwich.GramLogDifferentiationStatement := by
  intro k G D s hpos hG
  have hdet := Complex.pos_iff.mp hpos.det_pos
  have hd := hasDerivAt_det_inverse_trace G D s hG
    (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')
  have hre : HasDerivAt (fun t => (G t).det.re)
      ((G s).det * ((G s)⁻¹ * D).trace).re s := by
    convert! Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd using 1
  convert hre.log hdet.1.ne' using 1
  rw [Complex.mul_re, ← hdet.2]
  simp [hdet.1.ne']

end SFLean.Full.W.SDX019
