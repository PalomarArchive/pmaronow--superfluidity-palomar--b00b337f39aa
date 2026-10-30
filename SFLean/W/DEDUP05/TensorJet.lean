module

public import SFLean.W.DEDUP05.Tensor

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP05
open SFLean.Full.Thermal.Energy

def tensorParent {g : Geometry} {n : ℕ} (W : Lp ℂ 2 (pointLaw g))
    (D : Fin 3 → Lp ℂ 2 (pointLaw g)) (p : Direction (n+1)) :
    Jet g n →L[ℂ] Scalar g (n+1) :=
  Fin.cases ((headTensor g n (D p.2)).comp (.fst ℂ _ _))
    (fun i => (headTensor g n W).comp
      ((ContinuousLinearMap.proj (i,p.2)).comp (.snd ℂ _ _))) p.1

def prependJet {g : Geometry} {n : ℕ} (W : Lp ℂ 2 (pointLaw g))
    (D : Fin 3 → Lp ℂ 2 (pointLaw g)) : Jet g n →L[ℂ] Jet g (n+1) :=
  ((headTensor g n W).comp (.fst ℂ _ _)).prod (.pi (tensorParent W D))

def tensorFunction {n : ℕ} (f : Config n → ℂ) (W : Point → ℂ) (Y : Config (n+1)) : ℂ :=
  f (Fin.tail Y) * W (Y 0)

theorem tensorFunction_smooth {n : ℕ} {f : Config n → ℂ} {W : Point → ℂ}
    (hf : ContDiff ℝ ∞ f) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (tensorFunction f W) :=
  (hf.comp (contDiff_pi.mpr fun i => contDiff_apply ℝ Point i.succ)).mul
    (hW.comp (contDiff_apply ℝ Point 0))

def tailLinear (n : ℕ) : Config (n+1) →L[ℝ] Config n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

theorem tailLinear_single_zero (n : ℕ) (c : Fin 3) :
    tailLinear n (Pi.single 0 (Pi.single c 1)) = 0 := by
  ext i d
  simp [tailLinear]

theorem tailLinear_single_succ (n : ℕ) (i : Fin n) (c : Fin 3) :
    tailLinear n (Pi.single i.succ (Pi.single c 1)) = Pi.single i (Pi.single c 1) := by
  ext k d
  simp [tailLinear, Pi.single_apply]

theorem tensorFunction_derivative {n : ℕ} {f : Config n → ℂ} {W : Point → ℂ}
    (hf : ContDiff ℝ ∞ f) (hW : ContDiff ℝ ∞ W) (Y : Config (n+1))
    (p : Direction (n+1)) :
    derivative (n+1) (tensorFunction f W) p Y =
      Fin.cases (f (Fin.tail Y) * fderiv ℝ W (Y 0) (Pi.single p.2 1))
        (fun i => derivative n f (i,p.2) (Fin.tail Y) * W (Y 0)) p.1 := by
  have ht := (hf.differentiable (by simp) (Fin.tail Y)).hasFDerivAt.comp Y
    (tailLinear n).hasFDerivAt
  have hh := (hW.differentiable (by simp) (Y 0)).hasFDerivAt.comp Y
    (ContinuousLinearMap.proj (0 : Fin (n+1)) (R := ℝ) (φ := fun _ => Point)).hasFDerivAt
  have h := congrArg (fun d => d (Pi.single p.1 (Pi.single p.2 1))) (ht.mul hh).fderiv
  change derivative (n+1) (tensorFunction f W) p Y = _ at h
  rw [h]
  rcases p with ⟨i,c⟩
  cases i using Fin.cases <;>
    simp [ContinuousLinearMap.comp_apply, tailLinear_single_zero, tailLinear_single_succ,
      derivative, Fin.succ_ne_zero, mul_comm]

theorem tensorFunction_memLp {g : Geometry} {n : ℕ} {f : Config n → ℂ} {W : Point → ℂ}
    (hf : MemLp f 2 (configLaw g n)) (hW : MemLp W 2 (pointLaw g)) :
    MemLp (tensorFunction f W) 2 (configLaw g (n+1)) := by
  apply MemLp.ae_eq _ (Lp.memLp (headTensor g n (hW.toLp W) (hf.toLp f)))
  filter_upwards [headTensor_toLp_coe g n hW (hf.toLp f),
    (tail_quasi g n).ae_eq_comp hf.coeFn_toLp] with Y hY ht
  change hf.toLp f (Fin.tail Y) = f (Fin.tail Y) at ht
  rw [hY, ht]
  rfl

theorem tensorFunction_derivative_memLp {g : Geometry} {n : ℕ}
    {f : Config n → ℂ} {W : Point → ℂ}
    (hf : ContDiff ℝ ∞ f) (hW : ContDiff ℝ ∞ W)
    (hfm : MemLp f 2 (configLaw g n)) (hWm : MemLp W 2 (pointLaw g))
    (hfd : ∀ p, MemLp (derivative n f p) 2 (configLaw g n))
    (hWd : ∀ c, MemLp (fun y => fderiv ℝ W y (Pi.single c 1)) 2 (pointLaw g))
    (p : Direction (n+1)) :
    MemLp (derivative (n+1) (tensorFunction f W) p) 2 (configLaw g (n+1)) := by
  rcases p with ⟨i,c⟩
  cases i using Fin.cases with
  | zero =>
    convert tensorFunction_memLp hfm (hWd c) using 1
    funext Y
    exact tensorFunction_derivative hf hW Y (0,c)
  | succ i =>
    convert tensorFunction_memLp (hfd (i,c)) hWm using 1
    funext Y
    exact tensorFunction_derivative hf hW Y (i.succ,c)

theorem prependJet_function {g : Geometry} {n : ℕ} {f : Config n → ℂ} {W : Point → ℂ}
    (hf : ContDiff ℝ ∞ f) (hW : ContDiff ℝ ∞ W)
    (hfm : MemLp f 2 (configLaw g n)) (hWm : MemLp W 2 (pointLaw g))
    (hfd : ∀ p, MemLp (derivative n f p) 2 (configLaw g n))
    (hWd : ∀ c, MemLp (fun y => fderiv ℝ W y (Pi.single c 1)) 2 (pointLaw g)) :
    prependJet (hWm.toLp W) (fun c => (hWd c).toLp _)
        (hfm.toLp f, fun p => (hfd p).toLp _) =
      ((tensorFunction_memLp hfm hWm).toLp _, fun p =>
        (tensorFunction_derivative_memLp hf hW hfm hWm hfd hWd p).toLp _) := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [headTensor_toLp_coe g n hWm (hfm.toLp f),
      (tail_quasi g n).ae_eq_comp hfm.coeFn_toLp,
      (tensorFunction_memLp hfm hWm).coeFn_toLp] with Y h1 h2 h3
    change headTensor g n (hWm.toLp W) (hfm.toLp f) Y = _
    change hfm.toLp f (Fin.tail Y) = f (Fin.tail Y) at h2
    rw [h1, h2, h3]
    rfl
  · funext ⟨i,c⟩
    apply Lp.ext
    cases i using Fin.cases with
    | zero =>
      filter_upwards [headTensor_toLp_coe g n (hWd c) (hfm.toLp f),
        (tail_quasi g n).ae_eq_comp hfm.coeFn_toLp,
        (tensorFunction_derivative_memLp hf hW hfm hWm hfd hWd (0,c)).coeFn_toLp]
        with Y h1 h2 h3
      change headTensor g n ((hWd c).toLp _) (hfm.toLp f) Y = _
      change hfm.toLp f (Fin.tail Y) = f (Fin.tail Y) at h2
      rw [h1, h2, h3, tensorFunction_derivative hf hW, Fin.cases_zero]
    | succ i =>
      filter_upwards [headTensor_toLp_coe g n hWm ((hfd (i,c)).toLp _),
        (tail_quasi g n).ae_eq_comp (hfd (i,c)).coeFn_toLp,
        (tensorFunction_derivative_memLp hf hW hfm hWm hfd hWd (i.succ,c)).coeFn_toLp]
        with Y h1 h2 h3
      change headTensor g n (hWm.toLp _) ((hfd (i,c)).toLp _) Y = _
      change (hfd (i,c)).toLp _ (Fin.tail Y) = derivative n f (i,c) (Fin.tail Y) at h2
      rw [h1, h2, h3, tensorFunction_derivative hf hW, Fin.cases_succ]

end SFLean.Full.W.DEDUP05
