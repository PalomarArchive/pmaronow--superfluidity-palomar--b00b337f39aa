module

public import SFLean.W.ENW016.ScalarOrder
public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

namespace SFLean.Full.W.ENW016

noncomputable section

open SFLean.Full.Entropy Filter
open scoped BigOperators Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I J K L : Type*}

theorem cfc_real_apply_eigenvector {T : E →L[ℂ] E} (hs : T.IsSymmetric)
    {x : E} {p : ℝ} (he : T x = (p : ℂ) • x) (f : ℝ → ℝ) (hf : Continuous f) :
    cfc f T x = (f p : ℂ) • x := by
  rw [cfc_real_eq_complex f hs.isSelfAdjoint]
  have hcont : Continuous (fun z : ℂ => (f z.re : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.comp Complex.continuous_re)
  simpa only [Complex.ofReal_re] using
    Vendor.QuantumTrace.cfc_apply_eigenvector hs he _ hcont.continuousOn

theorem tsum_basis_cfc (b : HilbertBasis I ℂ E) {T : E →L[ℂ] E} (hs : T.IsSymmetric)
    (p : I → ℝ) (he : ∀ i, T (b i) = (p i : ℂ) • b i)
    (f : ℝ → ℝ) (hf : Continuous f) (hfn : ∀ x, 0 ≤ f x) (x : E) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (b i) x‖ ^ 2) * ENNReal.ofReal (f (p i))) =
      ENNReal.ofReal (inner ℂ x (cfc f T x)).re := by
  have hh := Vendor.QuantumTrace.hasSum_quadratic_eigenbasis b (cfc f T)
    (fun i => f (p i)) (fun i => cfc_real_apply_eigenvector hs (he i) f hf) x
  calc
    _ = ∑' i, ENNReal.ofReal (f (p i) * ‖inner ℂ (b i) x‖ ^ 2) := by
      apply tsum_congr
      intro i
      rw [mul_comm (f (p i)), ENNReal.ofReal_mul (sq_nonneg _)]
    _ = ENNReal.ofReal (∑' i, f (p i) * ‖inner ℂ (b i) x‖ ^ 2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hfn _) (sq_nonneg _)) hh.summable).symm
    _ = _ := congrArg ENNReal.ofReal hh.tsum_eq

def kernelSum (b : HilbertBasis I ℂ E) (p : I → ℝ)
    (c : HilbertBasis J ℂ E) (q : J → ℝ) (F : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ∑' ij : I × J, ENNReal.ofReal (‖inner ℂ (c ij.2) (b ij.1)‖ ^ 2) *
    ENNReal.ofReal (F (p ij.1) (q ij.2))

theorem kernelSum_eval_first (b : HilbertBasis I ℂ E) {T : E →L[ℂ] E}
    (hs : T.IsSymmetric) (p : I → ℝ) (he : ∀ i, T (b i) = (p i : ℂ) • b i)
    (c : HilbertBasis J ℂ E) (q : J → ℝ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ y, Continuous (fun x => F x y)) (hFn : ∀ x y, 0 ≤ F x y) :
    kernelSum b p c q F =
      ∑' j, ENNReal.ofReal (inner ℂ (c j) (cfc (fun x => F x (q j)) T (c j))).re := by
  unfold kernelSum
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  apply tsum_congr
  intro j
  simpa only [norm_inner_symm] using
    tsum_basis_cfc b hs p he (fun x => F x (q j)) (hF _) (fun x => hFn x _) (c j)

omit [CompleteSpace E] in
theorem kernelSum_swap (b : HilbertBasis I ℂ E) (p : I → ℝ)
    (c : HilbertBasis J ℂ E) (q : J → ℝ) (F : ℝ → ℝ → ℝ) :
    kernelSum b p c q F = kernelSum c q b p (fun x y => F y x) := by
  unfold kernelSum
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod', ENNReal.tsum_comm]
  apply tsum_congr
  intro j
  apply tsum_congr
  intro i
  rw [norm_inner_symm]

theorem kernelSum_basis_independent {T S : E →L[ℂ] E}
    (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (b : HilbertBasis I ℂ E) (p : I → ℝ) (he : ∀ i, T (b i) = (p i : ℂ) • b i)
    (b' : HilbertBasis K ℂ E) (p' : K → ℝ) (he' : ∀ i, T (b' i) = (p' i : ℂ) • b' i)
    (c : HilbertBasis J ℂ E) (q : J → ℝ) (hf : ∀ j, S (c j) = (q j : ℂ) • c j)
    (c' : HilbertBasis L ℂ E) (q' : L → ℝ) (hf' : ∀ j, S (c' j) = (q' j : ℂ) • c' j)
    (F : ℝ → ℝ → ℝ) (hFl : ∀ y, Continuous (fun x => F x y))
    (hFr : ∀ x, Continuous (F x)) (hFn : ∀ x y, 0 ≤ F x y) :
    kernelSum b p c q F = kernelSum b' p' c' q' F := by
  have hfirst : kernelSum b p c q F = kernelSum b' p' c q F := by
    rw [kernelSum_eval_first b hT p he c q F hFl hFn,
      kernelSum_eval_first b' hT p' he' c q F hFl hFn]
  rw [hfirst, kernelSum_swap b' p' c q F, kernelSum_swap b' p' c' q' F]
  rw [kernelSum_eval_first c hS q hf b' p' (fun x y => F y x) hFr (fun x y => hFn y x),
    kernelSum_eval_first c' hS q' hf' b' p' (fun x y => F y x) hFr (fun x y => hFn y x)]

def regularizedKernel (e x y : ℝ) : ℝ :=
  (max x 0 + e) * Real.log (max x 0 + e) -
    (max x 0 + e) * Real.log (max y 0 + e) + max y 0 - max x 0

theorem regularizedKernel_nonneg {e : ℝ} (he : 0 < e) (x y : ℝ) :
    0 ≤ regularizedKernel e x y := by
  have h := scalarRelative_real_nonneg (p := max x 0 + e) (q := max y 0 + e)
    (by positivity) (by positivity)
  unfold regularizedKernel
  linarith

theorem regularizedKernel_continuous_left (e y : ℝ) :
    Continuous (fun x => regularizedKernel e x y) := by
  have hc : Continuous (fun x : ℝ => max x 0 + e) := by fun_prop
  exact (((Real.continuous_mul_log.comp hc).sub (hc.mul_const _)).add continuous_const).sub
    (continuous_id.max continuous_const)

theorem regularizedKernel_continuous_right {e : ℝ} (he : 0 < e) (x : ℝ) :
    Continuous (regularizedKernel e x) := by
  have hc : Continuous (fun y : ℝ => max y 0 + e) := by fun_prop
  have hl := hc.log (fun y => ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right y 0) he))
  exact ((continuous_const.sub (hl.const_mul _)).add
    (continuous_id.max continuous_const)).sub continuous_const

theorem regularizedKernel_eq_scalar {e x y : ℝ} (he : 0 < e) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal (regularizedKernel e x y) = scalarRelative (x + e) (y + e) := by
  rw [scalarRelative_of_pos_right (add_pos_of_nonneg_of_pos hy he)]
  unfold regularizedKernel
  rw [max_eq_left hx, max_eq_left hy]
  congr 1
  ring

omit [CompleteSpace E] in
theorem relativeEntropy_eq_liminf_kernel (b : HilbertBasis I ℂ E) (p : I → ℝ)
    (c : HilbertBasis J ℂ E) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    relativeEntropy b p c q =
      liminf (fun n : ℕ => kernelSum b p c q (regularizedKernel (1 / (n + 1)))) atTop := by
  change (∑' ij : I × J, ENNReal.ofReal (‖inner ℂ (c ij.2) (b ij.1)‖ ^ 2) *
    scalarRelative (p ij.1) (q ij.2)) = _
  rw [tsum_scalarRelative_eq_liminf (fun ij : I × J => ‖inner ℂ (c ij.2) (b ij.1)‖ ^ 2)
    (fun ij => p ij.1) (fun ij => q ij.2) (fun ij => hp ij.1) (fun ij => hq ij.2)]
  congr 1
  funext n
  unfold kernelSum
  apply tsum_congr
  intro ij
  rw [regularizedKernel_eq_scalar (by positivity) (hp ij.1) (hq ij.2)]

/-- Complete nonnegative spectral decompositions give the same extended relative entropy. -/
theorem relativeEntropy_basis_independent {T S : E →L[ℂ] E}
    (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (b : HilbertBasis I ℂ E) (p : I → ℝ) (hp : Spectral b T p)
    (b' : HilbertBasis K ℂ E) (p' : K → ℝ) (hp' : Spectral b' T p')
    (c : HilbertBasis J ℂ E) (q : J → ℝ) (hq : Spectral c S q)
    (c' : HilbertBasis L ℂ E) (q' : L → ℝ) (hq' : Spectral c' S q') :
    relativeEntropy b p c q = relativeEntropy b' p' c' q' := by
  rw [relativeEntropy_eq_liminf_kernel b p c q hp.1 hq.1,
    relativeEntropy_eq_liminf_kernel b' p' c' q' hp'.1 hq'.1]
  congr 1
  funext n
  exact kernelSum_basis_independent hT hS b p hp.2 b' p' hp'.2 c q hq.2 c' q' hq'.2
    _ (regularizedKernel_continuous_left _) (regularizedKernel_continuous_right (by positivity))
    (regularizedKernel_nonneg (by positivity))

end

end SFLean.Full.W.ENW016
