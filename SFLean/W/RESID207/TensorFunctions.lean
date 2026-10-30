module

public import SFLean.W.RESID207.TensorContinuity
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.W.RESID207
open Thermal.Energy THW079

def oldProjection (n k : ℕ) : Config (n+k) →L[ℝ] Config n :=
  .pi fun i => .proj (Fin.castAdd k i)

def newProjection (n k : ℕ) : Config (n+k) →L[ℝ] Config k :=
  .pi fun i => .proj (Fin.natAdd n i)

def splitHomeomorph (n k : ℕ) : Config (n+k) ≃ₜ Config n × Config k where
  toEquiv := (splitConfig n k).toEquiv
  continuous_toFun := (oldProjection n k).continuous.prodMk (newProjection n k).continuous
  continuous_invFun := by
    apply continuous_pi
    intro i
    induction i using Fin.addCases with
    | left i =>
        simpa only [splitConfig, Fin.addCases_left] using
          (show Continuous (fun X : Config n × Config k => X.1 i) by fun_prop)
    | right i =>
        simpa only [splitConfig, Fin.addCases_right] using
          (show Continuous (fun X : Config n × Config k => X.2 i) by fun_prop)

def tensorFunction {n k : ℕ} (f : Config n → ℂ) (h : Config k → ℂ) :
    Config (n+k) → ℂ :=
  fun X => f (oldProjection n k X) * h (newProjection n k X)

theorem tensorFunction_smooth {n k : ℕ} {f : Config n → ℂ} {h : Config k → ℂ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (tensorFunction f h) :=
  (hf.comp (oldProjection n k).contDiff).mul (hh.comp (newProjection n k).contDiff)

theorem memLp_tensorFunction {g : Geometry} {n k : ℕ}
    {f : Config n → ℂ} {h : Config k → ℂ}
    (hf : MemLp f 2 (configLaw g n)) (hh : MemLp h 2 (configLaw g k)) :
    MemLp (tensorFunction f h) 2 (configLaw g (n+k)) := by
  let := configLaw_sigmaFinite g n
  let := configLaw_sigmaFinite g k
  have hm : MemLp (fun z : Config n × Config k => f z.1 * h z.2) 2
      ((configLaw g n).prod (configLaw g k)) := by
    apply (memLp_two_iff_integrable_sq_norm
      (hf.aestronglyMeasurable.comp_fst.mul hh.aestronglyMeasurable.comp_snd)).2
    simpa only [Pi.mul_apply, norm_mul, mul_pow] using
      (hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).mul_prod
        (hh.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
  exact hm.comp_measurePreserving (splitConfig_preserving g n k)

theorem tensorConfig_toLp {g : Geometry} {n k : ℕ}
    {f : Config n → ℂ} {h : Config k → ℂ}
    (hf : MemLp f 2 (configLaw g n)) (hh : MemLp h 2 (configLaw g k)) :
    tensorConfig g n k (hh.toLp h) (hf.toLp f) =
      (memLp_tensorFunction hf hh).toLp (tensorFunction f h) := by
  let := configLaw_sigmaFinite g n
  let := configLaw_sigmaFinite g k
  apply Lp.ext
  have hfa := (splitConfig_preserving g n k).quasiMeasurePreserving.ae_eq_comp
    (quasiMeasurePreserving_fst.ae_eq_comp hf.coeFn_toLp)
  have hha := (splitConfig_preserving g n k).quasiMeasurePreserving.ae_eq_comp
    (quasiMeasurePreserving_snd.ae_eq_comp hh.coeFn_toLp)
  filter_upwards [coe_tensorConfig g n k (hh.toLp h) (hf.toLp f),
    (memLp_tensorFunction hf hh).coeFn_toLp, hfa, hha] with X ha hb hc hd
  exact ha.trans ((congrArg₂ (· * ·) hc hd).trans hb.symm)

@[simp] theorem oldProjection_old {n k : ℕ} (i : Fin n) (c : Fin 3) :
    oldProjection n k (Pi.single (Fin.castAdd k i) (Pi.single c (1 : ℝ))) =
      Pi.single i (Pi.single c 1) := by
  ext j d
  simp [oldProjection, Pi.single_apply, Fin.castAdd_inj]

@[simp] theorem newProjection_old {n k : ℕ} (i : Fin n) (c : Fin 3) :
    newProjection n k (Pi.single (Fin.castAdd k i) (Pi.single c (1 : ℝ))) = 0 := by
  ext j d
  have hne : Fin.natAdd n j ≠ Fin.castAdd k i := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  simp [newProjection, hne]

@[simp] theorem oldProjection_new {n k : ℕ} (i : Fin k) (c : Fin 3) :
    oldProjection n k (Pi.single (Fin.natAdd n i) (Pi.single c (1 : ℝ))) = 0 := by
  ext j d
  have hne : Fin.castAdd k j ≠ Fin.natAdd n i := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  simp [oldProjection, hne]

@[simp] theorem newProjection_new {n k : ℕ} (i : Fin k) (c : Fin 3) :
    newProjection n k (Pi.single (Fin.natAdd n i) (Pi.single c (1 : ℝ))) =
      Pi.single i (Pi.single c 1) := by
  ext j d
  simp [newProjection, Pi.single_apply, Fin.natAdd_inj]

theorem derivative_tensorFunction_old {n k : ℕ} {f : Config n → ℂ}
    {h : Config k → ℂ} (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (i : Fin n) (c : Fin 3) :
    derivative (n+k) (tensorFunction f h) (Fin.castAdd k i,c) =
      tensorFunction (derivative n f (i,c)) h := by
  funext X
  have hF := (hf (oldProjection n k X)).hasFDerivAt.comp X (oldProjection n k).hasFDerivAt
  have hH := (hh (newProjection n k X)).hasFDerivAt.comp X (newProjection n k).hasFDerivAt
  have he : fderiv ℝ (tensorFunction f h) X =
      f (oldProjection n k X) • ((fderiv ℝ h (newProjection n k X)).comp (newProjection n k)) +
      h (newProjection n k X) • ((fderiv ℝ f (oldProjection n k X)).comp (oldProjection n k)) :=
    (hF.mul hH).fderiv
  change fderiv ℝ (tensorFunction f h) X _ = _
  rw [he]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    newProjection_old, oldProjection_old, map_zero, smul_eq_mul, mul_zero, zero_add]
  exact mul_comm _ _

theorem derivative_tensorFunction_new {n k : ℕ} {f : Config n → ℂ}
    {h : Config k → ℂ} (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (i : Fin k) (c : Fin 3) :
    derivative (n+k) (tensorFunction f h) (Fin.natAdd n i,c) =
      tensorFunction f (derivative k h (i,c)) := by
  funext X
  have hF := (hf (oldProjection n k X)).hasFDerivAt.comp X (oldProjection n k).hasFDerivAt
  have hH := (hh (newProjection n k X)).hasFDerivAt.comp X (newProjection n k).hasFDerivAt
  have he : fderiv ℝ (tensorFunction f h) X =
      f (oldProjection n k X) • ((fderiv ℝ h (newProjection n k X)).comp (newProjection n k)) +
      h (newProjection n k X) • ((fderiv ℝ f (oldProjection n k X)).comp (oldProjection n k)) :=
    (hF.mul hH).fderiv
  change fderiv ℝ (tensorFunction f h) X _ = _
  rw [he]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    newProjection_new, oldProjection_new, map_zero, smul_eq_mul, mul_zero, add_zero]
  rfl

end SFLean.Full.W.RESID207
