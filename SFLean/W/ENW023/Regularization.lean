module

public import SFLean.W.ENW023.Basics

@[expose] public section

namespace SFLean.Full.W.ENW023
noncomputable section
open SFLean.Full.Entropy
open SFLean.Full.Entropy.Vendor.QuantumTrace
open scoped BigOperators Topology ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I : Type*}

theorem cfc_real_eigen {A : E →L[ℂ] E} (hA : A.IsSymmetric) {x : E} {p : ℝ}
    (he : A x = (p : ℂ) • x) (f : ℝ → ℝ) (hf : Continuous f) :
    cfc f A x = (f p : ℂ) • x := by
  rw [cfc_real_eq_complex f hA.isSelfAdjoint]
  exact cfc_apply_eigenvector hA he (fun z : ℂ => (f z.re : ℂ))
    (Complex.continuous_ofReal.comp (hf.comp Complex.continuous_re)).continuousOn

def logCap (ε : ℝ) (T : E →L[ℂ] E) : E →L[ℂ] E :=
  Real.log (1 + ε) • 1 - CFC.log (T + ε • 1)

def logCapValue (ε p : ℝ) : ℝ := Real.log (1 + ε) - Real.log (p + ε)

theorem log_shift_cfc {T : E →L[ℂ] E} (hT : T.IsPositive) {ε : ℝ} (hε : 0 < ε) :
    CFC.log (T + ε • 1) = cfc (fun x : ℝ => Real.log (max ε (x + ε))) T := by
  have hn : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hc : ContinuousOn Real.log ((fun x : ℝ => x + ε) '' spectrum ℝ T) := by
    apply Real.continuousOn_log.mono
    rintro _ ⟨x, hx, rfl⟩
    have hx0 := spectrum_nonneg_of_nonneg hn hx
    exact ne_of_gt (by linarith : 0 < x + ε)
  have hcomp := cfc_comp' Real.log (fun x : ℝ => x + ε) T hc
    (by fun_prop) hT.isSymmetric.isSelfAdjoint
  have hi : cfc (fun x : ℝ => x + ε) T = T + ε • 1 := by
    rw [cfc_add_const ε (fun x : ℝ => x) T (by fun_prop) hT.isSymmetric.isSelfAdjoint,
      cfc_id' ℝ T, Algebra.algebraMap_eq_smul_one]
  rw [hi] at hcomp
  rw [CFC.log, ← hcomp]
  apply cfc_congr
  intro x hx
  dsimp only
  rw [max_eq_right (le_add_of_nonneg_left (spectrum_nonneg_of_nonneg hn hx))]

theorem log_shift_eigen {T : E →L[ℂ] E} (hT : T.IsPositive) {ε p : ℝ}
    (hε : 0 < ε) (hp : 0 ≤ p) {x : E} (he : T x = (p : ℂ) • x) :
    CFC.log (T + ε • 1) x = (Real.log (p + ε) : ℂ) • x := by
  rw [log_shift_cfc hT hε]
  have hc : Continuous (fun x : ℝ => Real.log (max ε (x + ε))) := by
    apply Continuous.log
    · fun_prop
    · intro x
      exact ne_of_gt (lt_of_lt_of_le hε (le_max_left _ _))
  simpa only [max_eq_right (le_add_of_nonneg_left hp)] using
    cfc_real_eigen hT.isSymmetric he _ hc

theorem logCap_eigen {T : E →L[ℂ] E} (hT : T.IsPositive) {ε p : ℝ}
    (hε : 0 < ε) (hp : 0 ≤ p) {x : E} (he : T x = (p : ℂ) • x) :
    logCap ε T x = (logCapValue ε p : ℂ) • x := by
  simp only [logCap, sub_apply, smul_apply, one_apply_eq_self,
    log_shift_eigen hT hε hp he, logCapValue, Complex.ofReal_sub, sub_smul,
    Complex.coe_smul]

theorem logCap_positive {T : E →L[ℂ] E} (hT : T.IsPositive) (hT1 : T ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : (logCap ε T).IsPositive := by
  have hn : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hs : IsStrictlyPositive (T + ε • (1 : E →L[ℂ] E)) :=
    IsStrictlyPositive.nonneg_add hn (IsStrictlyPositive.smul hε isStrictlyPositive_one)
  have ht : IsStrictlyPositive ((1 + ε) • (1 : E →L[ℂ] E)) :=
    IsStrictlyPositive.smul (by linarith) isStrictlyPositive_one
  have hle : T + ε • (1 : E →L[ℂ] E) ≤ (1 + ε) • 1 := by
    simpa only [add_smul, one_smul] using add_le_add hT1 (le_refl (ε • (1 : E →L[ℂ] E)))
  have hh := CFC.log_monotoneOn hs ht hle
  have heq : CFC.log ((1 + ε) • (1 : E →L[ℂ] E)) = Real.log (1 + ε) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, CFC.log_algebraMap,
      Algebra.algebraMap_eq_smul_one]
  rw [heq] at hh
  exact ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hh)

theorem diagonal_logCap_le {T S : E →L[ℂ] E} (hT : T.IsPositive) (hS : S.IsPositive)
    {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) (hle : w • T ≤ S)
    (b : HilbertBasis I ℂ E) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (he : ∀ i, T (b i) = (p i : ℂ) • b i) (i : I) :
    diagonal b (logCap ε S) i ≤ logCapValue ε (w * p i) := by
  have hTw : (w • T).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp
      (smul_nonneg hw (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT))
  have hnT := ContinuousLinearMap.nonneg_iff_isPositive.mpr hTw
  have hnS := ContinuousLinearMap.nonneg_iff_isPositive.mpr hS
  have hstrict := IsStrictlyPositive.smul hε (isStrictlyPositive_one (A := E →L[ℂ] E))
  have hh := CFC.log_monotoneOn (IsStrictlyPositive.nonneg_add hnT hstrict) (IsStrictlyPositive.nonneg_add hnS hstrict)
    (add_le_add hle (le_refl (ε • (1 : E →L[ℂ] E))))
  have hlog : (CFC.log (S + ε • 1) - CFC.log (w • T + ε • 1)).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hh)
  have hev (j : I) : (w • T) (b j) = ((w * p j : ℝ) : ℂ) • b j := by
    simp only [smul_apply, he, Complex.ofReal_mul, mul_smul, Complex.coe_smul]
  have hdiag := hlog.re_inner_nonneg_right (b i)
  have hd : diagonal b (CFC.log (w • T + ε • 1)) i = Real.log (w * p i + ε) :=
    diagonal_eigen b (fun j => log_shift_eigen hTw hε (mul_nonneg hw (hp j)) (hev j)) i
  have hc : diagonal b (Real.log (1 + ε) • (1 : E →L[ℂ] E)) i = Real.log (1 + ε) := by
    apply diagonal_eigen b
    intro j
    simp only [smul_apply, one_apply_eq_self, Complex.coe_smul]
  change _ ≤ Real.log (1 + ε) - Real.log (w * p i + ε)
  change (inner ℂ (b i) ((Real.log (1 + ε) • (1 : E →L[ℂ] E) -
    CFC.log (S + ε • 1)) (b i))).re ≤ _
  simp only [sub_apply, inner_sub_right, Complex.sub_re] at hdiag ⊢
  change 0 ≤ diagonal b (CFC.log (S + ε • 1)) i -
    diagonal b (CFC.log (w • T + ε • 1)) i at hdiag
  change diagonal b (Real.log (1 + ε) • (1 : E →L[ℂ] E)) i -
    diagonal b (CFC.log (S + ε • 1)) i ≤ _
  rw [hd] at hdiag
  rw [hc]
  linarith

theorem scalar_logCap_upper {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    r * logCapValue ε r ≤ Real.negMulLog r + r * Real.log (1 + ε) := by
  by_cases hz : r = 0
  · simp [hz]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hl := Real.log_le_log hrp (by linarith : r ≤ r + ε)
  dsimp [logCapValue, Real.negMulLog]
  nlinarith [mul_le_mul_of_nonneg_left hl hr]

end
end SFLean.Full.W.ENW023
