module

public import SFLean.W.RESID323.Pairing
public import SFLean.W.RESID407S.Smooth

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID407S
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.RESID323

theorem config_pair_left {g : Geometry} {n k : ℕ}
    (f : Config (n + k) → ℂ) (hf : MemLp f 2 (configLaw g (n + k)))
    (hs : ∀ Y : Config k, MemLp (fun X => f (Fin.append X Y)) 2
      (configLaw g n))
    (v : Scalar g n) (w : Scalar g k) :
    Integrable (fun Y => inner ℂ ((hs Y).toLp (fun X => f (Fin.append X Y))) v * w Y)
      (configLaw g k) ∧
    inner ℂ (hf.toLp f) (THW079.tensorConfig g n k w v) =
      ∫ Y, inner ℂ ((hs Y).toLp (fun X => f (Fin.append X Y))) v * w Y
        ∂configLaw g k := by
  let := THW079.configLaw_sigmaFinite g n
  let := THW079.configLaw_sigmaFinite g k
  have h := tensor_pair_left (fun Z : Config n × Config k => f (Fin.append Z.1 Z.2))
    (hf.comp_measurePreserving (THW008.append_measurePreserving g n k)) hs v w
  exact ⟨h.1, (inner_toLp_tensorConfig f hf v w).trans h.2⟩

theorem config_pair_right {g : Geometry} {n k : ℕ}
    (f : Config (n + k) → ℂ) (hf : MemLp f 2 (configLaw g (n + k)))
    (hs : ∀ X : Config n, MemLp (fun Y => f (Fin.append X Y)) 2
      (configLaw g k))
    (v : Scalar g n) (w : Scalar g k) :
    Integrable (fun X => inner ℂ ((hs X).toLp (fun Y => f (Fin.append X Y))) w * v X)
      (configLaw g n) ∧
    inner ℂ (hf.toLp f) (THW079.tensorConfig g n k w v) =
      ∫ X, inner ℂ ((hs X).toLp (fun Y => f (Fin.append X Y))) w * v X
        ∂configLaw g n := by
  let := THW079.configLaw_sigmaFinite g n
  let := THW079.configLaw_sigmaFinite g k
  have h := tensor_pair_right (fun Z : Config n × Config k => f (Fin.append Z.1 Z.2))
    (hf.comp_measurePreserving (THW008.append_measurePreserving g n k)) hs v w
  exact ⟨h.1, (inner_toLp_tensorConfig f hf v w).trans h.2⟩

theorem left_scalar_pair {g : Geometry} {n k : ℕ} (f : Config (n + k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hp : periodic g (n + k) f) (hc : compactGuard g f)
    (v : Scalar g n) (w : Scalar g k) :
    Integrable (fun Y => inner ℂ (leftJet f hf hp hc Y).1 v * w Y)
      (configLaw g k) ∧
    inner ℂ (testJet f hf hp hc).1 (THW079.tensorConfig g n k w v) =
      ∫ Y, inner ℂ (leftJet f hf hp hc Y).1 v * w Y ∂configLaw g k :=
  config_pair_left f (smooth_memLp hf hp hc)
    (fun Y => (smooth_memLp (hf.comp (THW008.contDiff_append_left n k Y)) (THW008.periodic_append hp Y)
      (compact_append_left hc Y))) v w

theorem right_scalar_pair {g : Geometry} {n k : ℕ} (f : Config (n + k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hp : periodic g (n + k) f) (hc : compactGuard g f)
    (v : Scalar g n) (w : Scalar g k) :
    Integrable (fun X => inner ℂ (rightJet f hf hp hc X).1 w * v X)
      (configLaw g n) ∧
    inner ℂ (testJet f hf hp hc).1 (THW079.tensorConfig g n k w v) =
      ∫ X, inner ℂ (rightJet f hf hp hc X).1 w * v X ∂configLaw g n :=
  config_pair_right f (smooth_memLp hf hp hc)
    (fun X => (smooth_memLp (hf.comp (contDiff_append_right n k X)) (periodic_append_right hp X)
      (compact_append_right hc X))) v w

theorem left_gradient_pair {g : Geometry} {n k : ℕ} (f : Config (n + k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hp : periodic g (n + k) f) (hc : compactGuard g f) (p : Direction n)
    (v : Scalar g n) (w : Scalar g k) :
    Integrable (fun Y => inner ℂ ((leftJet f hf hp hc Y).2 p) v * w Y)
      (configLaw g k) ∧
    inner ℂ ((testJet f hf hp hc).2 (Fin.castAdd k p.1, p.2))
      (THW079.tensorConfig g n k w v) =
      ∫ Y, inner ℂ ((leftJet f hf hp hc Y).2 p) v * w Y ∂configLaw g k := by
  let hs (Y : Config k) : MemLp
      (fun X => derivative (n + k) f (Fin.castAdd k p.1,p.2) (Fin.append X Y)) 2
      (configLaw g n) := by
    rw [← THW008.derivative_append hf Y p]
    exact (smooth_derivative_memLp (hf.comp (THW008.contDiff_append_left n k Y)) (THW008.periodic_append hp Y)
      (compact_append_left hc Y) p)
  have heq (Y : Config k) : (hs Y).toLp _ = (leftJet f hf hp hc Y).2 p := by
    apply Lp.ext
    filter_upwards [(hs Y).coeFn_toLp,
      (smooth_derivative_memLp (hf.comp (THW008.contDiff_append_left n k Y)) (THW008.periodic_append hp Y)
        (compact_append_left hc Y) p).coeFn_toLp]
      with X hX hX'
    exact hX.trans ((congrFun (THW008.derivative_append hf Y p) X).symm.trans hX'.symm)
  have h := config_pair_left (derivative (n + k) f (Fin.castAdd k p.1,p.2))
    (smooth_derivative_memLp hf hp hc _) hs v w
  simpa only [heq, testJet] using h

theorem right_gradient_pair {g : Geometry} {n k : ℕ} (f : Config (n + k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hp : periodic g (n + k) f) (hc : compactGuard g f) (p : Direction k)
    (v : Scalar g n) (w : Scalar g k) :
    Integrable (fun X => inner ℂ ((rightJet f hf hp hc X).2 p) w * v X)
      (configLaw g n) ∧
    inner ℂ ((testJet f hf hp hc).2 (Fin.natAdd n p.1, p.2))
      (THW079.tensorConfig g n k w v) =
      ∫ X, inner ℂ ((rightJet f hf hp hc X).2 p) w * v X ∂configLaw g n := by
  let hs (X : Config n) : MemLp
      (fun Y => derivative (n + k) f (Fin.natAdd n p.1,p.2) (Fin.append X Y)) 2
      (configLaw g k) := by
    rw [← derivative_append_right hf X p]
    exact (smooth_derivative_memLp (hf.comp (contDiff_append_right n k X)) (periodic_append_right hp X)
      (compact_append_right hc X) p)
  have heq (X : Config n) : (hs X).toLp _ = (rightJet f hf hp hc X).2 p := by
    apply Lp.ext
    filter_upwards [(hs X).coeFn_toLp,
      (smooth_derivative_memLp (hf.comp (contDiff_append_right n k X)) (periodic_append_right hp X)
        (compact_append_right hc X) p).coeFn_toLp]
      with Y hY hY'
    exact hY.trans ((congrFun (derivative_append_right hf X p) Y).symm.trans hY'.symm)
  have h := config_pair_right (derivative (n + k) f (Fin.natAdd n p.1,p.2))
    (smooth_derivative_memLp hf hp hc _) hs v w
  simpa only [heq, testJet] using h

end SFLean.Full.W.RESID407S
