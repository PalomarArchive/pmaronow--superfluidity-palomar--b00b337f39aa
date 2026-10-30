module

public import SFLean.W.ENW016.Scalar
public import SFLean.Full.Entropy.Vendor.PartialTrace

@[expose] public section

namespace SFLean.Full.W.ENW016

noncomputable section

open SFLean.Full.Entropy Matrix
open Filter
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology ENNReal

variable {d : Type*} [Fintype d] [DecidableEq d]

def matrixOverlap (U V : Matrix.unitaryGroup d ℂ) (i j : d) : ℝ :=
  ‖((star U : Matrix d d ℂ) * (V : Matrix d d ℂ)) i j‖ ^ 2

theorem matrixOverlap_nonneg (U V : Matrix.unitaryGroup d ℂ) (i j : d) :
    0 ≤ matrixOverlap U V i j := sq_nonneg _

theorem sum_matrixOverlap_row (U V : Matrix.unitaryGroup d ℂ) (i : d) :
    ∑ j, matrixOverlap U V i j = 1 := by
  let W : Matrix.unitaryGroup d ℂ := star U * V
  have h := congrArg (fun A : Matrix d d ℂ => (A i i).re) (Unitary.coe_mul_star_self W)
  simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at h
  simpa only [matrixOverlap, W, Submonoid.coe_mul, Unitary.coe_star] using h

theorem sum_matrixOverlap_col (U V : Matrix.unitaryGroup d ℂ) (j : d) :
    ∑ i, matrixOverlap U V i j = 1 := by
  let W : Matrix.unitaryGroup d ℂ := star U * V
  have h := congrArg (fun A : Matrix d d ℂ => (A j j).re) (Unitary.coe_star_mul_self W)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum, RCLike.star_def, mul_comm (starRingEnd ℂ _) _,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
  simpa only [matrixOverlap, W, Submonoid.coe_mul, Unitary.coe_star] using h

theorem trace_diagonal_mul_unitary (U V : Matrix.unitaryGroup d ℂ)
    (f g : d → ℝ) :
    ((Matrix.diagonal (fun i => (f i : ℂ)) * (star U : Matrix d d ℂ) * (V : Matrix d d ℂ) *
      Matrix.diagonal (fun j => (g j : ℂ)) * (star V : Matrix d d ℂ) * (U : Matrix d d ℂ)).trace).re =
      ∑ i, ∑ j, matrixOverlap U V i j * f i * g j := by
  let W : Matrix d d ℂ := (star U : Matrix d d ℂ) * (V : Matrix d d ℂ)
  have heq : (star V : Matrix d d ℂ) * (U : Matrix d d ℂ) = star W := by
    simp [W]
  rw [Matrix.mul_assoc (Matrix.diagonal _) (star U : Matrix d d ℂ) (V : Matrix d d ℂ)]
  change ((Matrix.diagonal (fun i => (f i : ℂ)) * W * Matrix.diagonal (fun j => (g j : ℂ)) *
    (star V : Matrix d d ℂ) * (U : Matrix d d ℂ)).trace).re = _
  rw [Matrix.mul_assoc _ (star V : Matrix d d ℂ) (U : Matrix d d ℂ), heq]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.re_sum, Matrix.star_apply]
  apply Finset.sum_congr rfl
  intro j _
  change (((f i : ℂ) * W i j * (g j : ℂ)) * star (W i j)).re =
    ‖W i j‖ ^ 2 * f i * g j
  calc
    _ = ((f i : ℂ) * (g j : ℂ) * (W i j * star (W i j))).re := by ring_nf
    _ = _ := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]; ring

theorem trace_cfc_mul_cfc {M N : Matrix d d ℂ} (hM : M.IsHermitian)
    (hN : N.IsHermitian) (f g : ℝ → ℝ) :
    (cfc f M * cfc g N).trace.re =
      ∑ i, ∑ j, matrixOverlap hM.eigenvectorUnitary hN.eigenvectorUnitary i j *
        f (hM.eigenvalues i) * g (hN.eigenvalues j) := by
  rw [hM.cfc_eq, hN.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  convert trace_diagonal_mul_unitary hM.eigenvectorUnitary hN.eigenvectorUnitary
    (fun i => f (hM.eigenvalues i)) (fun j => g (hN.eigenvalues j)) using 1
  simp only [Matrix.mul_assoc]
  congr 2

def regularizedEigenvalue (D n : ℕ) (x : ℝ) : ℝ :=
  (1 + (D : ℝ) / (n + 1))⁻¹ * (x + 1 / (n + 1))

theorem regularizedEigenvalue_pos {D n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    0 < regularizedEigenvalue D n x := by
  unfold regularizedEigenvalue
  positivity

theorem regularizedMatrix_eq_cfc {M : Matrix d d ℂ} (hM : M.IsHermitian) (n : ℕ) :
    regularizedMatrix M n = cfc (regularizedEigenvalue (Fintype.card d) n) M := by
  symm
  unfold regularizedEigenvalue
  have hadd : cfc (fun x : ℝ => x + 1 / (n + 1)) M = M + (1 / (n + 1) : ℝ) • 1 := by
    have hid : cfc (fun x : ℝ => x) M = M := cfc_id' ℝ M hM.isSelfAdjoint
    simpa only [hid, Algebra.algebraMap_eq_smul_one] using
      (cfc_add_const (1 / (n + 1) : ℝ) (fun x : ℝ => x) M
        continuous_id.continuousOn hM.isSelfAdjoint)
  rw [cfc_const_mul _ _ _ (by fun_prop), hadd]
  simp only [regularizedMatrix]

theorem log_regularizedMatrix {M : Matrix d d ℂ} (hM : M.IsHermitian) (n : ℕ) :
    CFC.log (regularizedMatrix M n) =
      cfc (fun x => Real.log (regularizedEigenvalue (Fintype.card d) n x)) M := by
  have hf : (spectrum ℝ M).Finite := by
    rw [hM.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  rw [CFC.log, regularizedMatrix_eq_cfc hM]
  exact (cfc_comp Real.log (regularizedEigenvalue (Fintype.card d) n) M hM.isSelfAdjoint
    ((hf.image _).continuousOn Real.log) (hf.continuousOn _)).symm

theorem sum_regularizedEigenvalue {M : Matrix d d ℂ} (hM : M.IsHermitian)
    (htrace : M.trace.re = 1) (n : ℕ) :
    ∑ i, regularizedEigenvalue (Fintype.card d) n (hM.eigenvalues i) = 1 := by
  have he : ∑ i, hM.eigenvalues i = 1 := by
    have ht := Vendor.QuantumSSA.trace_cfc M hM (fun x => x)
    have hid : cfc (fun x : ℝ => x) M = M := cfc_id' ℝ M hM.isSelfAdjoint
    rw [hid] at ht
    simpa [htrace] using (congrArg Complex.re ht).symm
  unfold regularizedEigenvalue
  rw [← Finset.mul_sum, Finset.sum_add_distrib, he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hpos : 0 < 1 + (Fintype.card d : ℝ) / (n + 1) := by positivity
  field_simp

theorem trace_regularized_log {M : Matrix d d ℂ} (hM : M.IsHermitian) (n : ℕ) :
    (regularizedMatrix M n * CFC.log (regularizedMatrix M n)).trace.re =
      ∑ i, regularizedEigenvalue (Fintype.card d) n (hM.eigenvalues i) *
        Real.log (regularizedEigenvalue (Fintype.card d) n (hM.eigenvalues i)) := by
  rw [log_regularizedMatrix hM, regularizedMatrix_eq_cfc hM]
  have hf : (spectrum ℝ M).Finite := by
    rw [hM.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  rw [← cfc_mul _ _ M (hf.continuousOn _) (hf.continuousOn _),
    Vendor.QuantumSSA.trace_cfc M hM]
  simp

theorem regularizedRelative_spectral {M N : Matrix d d ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) (htrM : M.trace.re = 1)
    (htrN : N.trace.re = 1) (n : ℕ) :
    regularizedRelative M N n =
      ∑ i, ∑ j, ENNReal.ofReal (matrixOverlap hM.isHermitian.eigenvectorUnitary
        hN.isHermitian.eigenvectorUnitary i j) *
        scalarRelative
          (regularizedEigenvalue (Fintype.card d) n (hM.isHermitian.eigenvalues i))
          (regularizedEigenvalue (Fintype.card d) n (hN.isHermitian.eigenvalues j)) := by
  let U := hM.isHermitian.eigenvectorUnitary
  let V := hN.isHermitian.eigenvectorUnitary
  let p := fun i => regularizedEigenvalue (Fintype.card d) n (hM.isHermitian.eigenvalues i)
  let q := fun j => regularizedEigenvalue (Fintype.card d) n (hN.isHermitian.eigenvalues j)
  have hp (i : d) : 0 < p i := regularizedEigenvalue_pos (hM.eigenvalues_nonneg i)
  have hq (j : d) : 0 < q j := regularizedEigenvalue_pos (hN.eigenvalues_nonneg j)
  have hreal : (regularizedMatrix M n *
      (CFC.log (regularizedMatrix M n) - CFC.log (regularizedMatrix N n))).trace.re =
      ∑ i, ∑ j, matrixOverlap U V i j *
        (p i * Real.log (p i) - p i * Real.log (q j) + q j - p i) := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, trace_regularized_log hM.isHermitian]
    rw [regularizedMatrix_eq_cfc hM.isHermitian, log_regularizedMatrix hN.isHermitian,
      trace_cfc_mul_cfc hM.isHermitian hN.isHermitian]
    change (∑ i, p i * Real.log (p i)) -
      (∑ i, ∑ j, matrixOverlap U V i j * p i * Real.log (q j)) = _
    have hrow (f : d → ℝ) : ∑ i, ∑ j, matrixOverlap U V i j * f i = ∑ i, f i := by
      simp_rw [← Finset.sum_mul, sum_matrixOverlap_row, one_mul]
    have hcol (f : d → ℝ) : ∑ i, ∑ j, matrixOverlap U V i j * f j = ∑ j, f j := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, sum_matrixOverlap_col, one_mul]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hrow (fun i => p i * Real.log (p i)), hcol q, hrow p]
    rw [sum_regularizedEigenvalue hM.isHermitian htrM,
      sum_regularizedEigenvalue hN.isHermitian htrN]
    simp only [add_sub_cancel_right, ← mul_assoc]
  unfold regularizedRelative
  rw [hreal]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro j _
      rw [scalarRelative_of_pos_right (hq j), ENNReal.ofReal_mul (matrixOverlap_nonneg U V i j)]
    · intro j _
      exact mul_nonneg (matrixOverlap_nonneg U V i j) (scalarRelative_real_nonneg (hp i).le (hq j))
  · intro i _
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (matrixOverlap_nonneg U V i j) (scalarRelative_real_nonneg (hp i).le (hq j))

theorem scalarRelative_scale {c : ℝ} (hc : 0 < c) (p q : ℝ) :
    scalarRelative (c * p) (c * q) = ENNReal.ofReal c * scalarRelative p q := by
  by_cases hp : p = 0
  · subst p
    simp only [mul_zero, scalarRelative, ↓reduceIte]
    exact ENNReal.ofReal_mul hc.le
  by_cases hq : q = 0
  · subst q
    simp [scalarRelative, hp, hc.ne', ENNReal.ofReal_eq_zero, not_le.mpr hc]
  have hp' : c * p ≠ 0 := mul_ne_zero hc.ne' hp
  have hq' : c * q ≠ 0 := mul_ne_zero hc.ne' hq
  simp only [scalarRelative, hp, hq, hp', hq', ↓reduceIte]
  rw [← ENNReal.ofReal_mul hc.le]
  congr 1
  have heq : (c * p) / (c * q) = p / q := by field_simp
  rw [heq]
  ring

theorem tendsto_regularizedScalar (D : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun n => scalarRelative (regularizedEigenvalue D n p)
      (regularizedEigenvalue D n q)) atTop (𝓝 (scalarRelative p q)) := by
  have he : Tendsto (fun n : ℕ => (1 / (n + 1) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Tendsto (fun n : ℕ => (1 + (D : ℝ) / (n + 1))⁻¹) atTop (𝓝 (1 : ℝ)) := by
    have h : Tendsto (fun n : ℕ => 1 + (D : ℝ) / (n + 1)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [mul_one_div, mul_zero, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (he.const_mul (D : ℝ))
    simpa only [inv_one] using h.inv₀ one_ne_zero
  have hbase := tendsto_scalarRelative_add he (Eventually.of_forall (fun n => by positivity)) hp hq
  have h := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hc) (Or.inl (by simp))
    hbase (Or.inr (by simp))
  simp only [ENNReal.ofReal_one, one_mul] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  exact (scalarRelative_scale (by positivity) (p + 1 / (n + 1)) (q + 1 / (n + 1))).symm

/-- The finite regularization equals the full spectral sum, including singular supports. -/
theorem matrixRelative_spectral {M N : Matrix d d ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) (htrM : M.trace.re = 1)
    (htrN : N.trace.re = 1) :
    matrixRelative M N =
      ∑ i, ∑ j, ENNReal.ofReal (matrixOverlap hM.isHermitian.eigenvectorUnitary
        hN.isHermitian.eigenvectorUnitary i j) *
        scalarRelative (hM.isHermitian.eigenvalues i) (hN.isHermitian.eigenvalues j) := by
  unfold matrixRelative
  apply Tendsto.liminf_eq
  conv in (regularizedRelative M N) =>
    ext n
    rw [regularizedRelative_spectral hM hN htrM htrN]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _ |>.comp
    (tendsto_regularizedScalar (Fintype.card d) (hM.eigenvalues_nonneg i) (hN.eigenvalues_nonneg j))

end

end SFLean.Full.W.ENW016
