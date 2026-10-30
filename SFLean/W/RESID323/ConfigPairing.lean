module

public import SFLean.W.RESID323.Pairing
public import SFLean.W.RESID323.TestSlices

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID323
open SFLean.Full.Thermal.Energy

theorem config_pair_left (U : Set Point) {n k : ℕ}
    (f : Config (n + k) → ℂ) (hf : MemLp f 2 (configLaw (.container U) (n + k)))
    (hs : ∀ Y : Config k, MemLp (fun X => f (Fin.append X Y)) 2
      (configLaw (.container U) n))
    (v : Scalar (.container U) n) (w : Scalar (.container U) k) :
    Integrable (fun Y => inner ℂ ((hs Y).toLp (fun X => f (Fin.append X Y))) v * w Y)
      (configLaw (.container U) k) ∧
    inner ℂ (hf.toLp f) (THW079.tensorConfig (.container U) n k w v) =
      ∫ Y, inner ℂ ((hs Y).toLp (fun X => f (Fin.append X Y))) v * w Y
        ∂configLaw (.container U) k := by
  let := THW079.configLaw_sigmaFinite (.container U) n
  let := THW079.configLaw_sigmaFinite (.container U) k
  have h := tensor_pair_left (fun Z : Config n × Config k => f (Fin.append Z.1 Z.2))
    (hf.comp_measurePreserving (THW008.append_measurePreserving (.container U) n k)) hs v w
  exact ⟨h.1, (inner_toLp_tensorConfig f hf v w).trans h.2⟩

theorem config_pair_right (U : Set Point) {n k : ℕ}
    (f : Config (n + k) → ℂ) (hf : MemLp f 2 (configLaw (.container U) (n + k)))
    (hs : ∀ X : Config n, MemLp (fun Y => f (Fin.append X Y)) 2
      (configLaw (.container U) k))
    (v : Scalar (.container U) n) (w : Scalar (.container U) k) :
    Integrable (fun X => inner ℂ ((hs X).toLp (fun Y => f (Fin.append X Y))) w * v X)
      (configLaw (.container U) n) ∧
    inner ℂ (hf.toLp f) (THW079.tensorConfig (.container U) n k w v) =
      ∫ X, inner ℂ ((hs X).toLp (fun Y => f (Fin.append X Y))) w * v X
        ∂configLaw (.container U) n := by
  let := THW079.configLaw_sigmaFinite (.container U) n
  let := THW079.configLaw_sigmaFinite (.container U) k
  have h := tensor_pair_right (fun Z : Config n × Config k => f (Fin.append Z.1 Z.2))
    (hf.comp_measurePreserving (THW008.append_measurePreserving (.container U) n k)) hs v w
  exact ⟨h.1, (inner_toLp_tensorConfig f hf v w).trans h.2⟩

theorem left_scalar_pair (U : Set Point) {n k : ℕ} (f : Config (n + k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : Scalar (.container U) n) (w : Scalar (.container U) k) :
    Integrable (fun Y => inner ℂ (leftTestJet U f hf hc Y).1 v * w Y)
      (configLaw (.container U) k) ∧
    inner ℂ (compactJet U f hf hc).1 (THW079.tensorConfig (.container U) n k w v) =
      ∫ Y, inner ℂ (leftTestJet U f hf hc Y).1 v * w Y ∂configLaw (.container U) k :=
  config_pair_left U f (compact_memLp U hf hc)
    (fun Y => compact_memLp U (hf.comp (THW008.contDiff_append_left n k Y))
      (hc.comp_isClosedEmbedding (THW008.isClosedEmbedding_append_left n k Y))) v w

theorem right_scalar_pair (U : Set Point) {n k : ℕ} (f : Config (n + k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : Scalar (.container U) n) (w : Scalar (.container U) k) :
    Integrable (fun X => inner ℂ (rightTestJet U f hf hc X).1 w * v X)
      (configLaw (.container U) n) ∧
    inner ℂ (compactJet U f hf hc).1 (THW079.tensorConfig (.container U) n k w v) =
      ∫ X, inner ℂ (rightTestJet U f hf hc X).1 w * v X ∂configLaw (.container U) n :=
  config_pair_right U f (compact_memLp U hf hc)
    (fun X => compact_memLp U (hf.comp (contDiff_append_right n k X))
      (hc.comp_isClosedEmbedding (isClosedEmbedding_append_right n k X))) v w

theorem left_gradient_pair (U : Set Point) {n k : ℕ} (f : Config (n + k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (p : Direction n)
    (v : Scalar (.container U) n) (w : Scalar (.container U) k) :
    Integrable (fun Y => inner ℂ ((leftTestJet U f hf hc Y).2 p) v * w Y)
      (configLaw (.container U) k) ∧
    inner ℂ ((compactJet U f hf hc).2 (Fin.castAdd k p.1, p.2))
      (THW079.tensorConfig (.container U) n k w v) =
      ∫ Y, inner ℂ ((leftTestJet U f hf hc Y).2 p) v * w Y ∂configLaw (.container U) k := by
  let hs (Y : Config k) : MemLp
      (fun X => derivative (n + k) f (Fin.castAdd k p.1,p.2) (Fin.append X Y)) 2
      (configLaw (.container U) n) := by
    rw [← THW008.derivative_append hf Y p]
    exact THW018.compact_smooth_derivative_memLp U n
      (hf.comp (THW008.contDiff_append_left n k Y))
      (hc.comp_isClosedEmbedding (THW008.isClosedEmbedding_append_left n k Y)) p
  have heq (Y : Config k) : (hs Y).toLp _ = (leftTestJet U f hf hc Y).2 p := by
    apply Lp.ext
    filter_upwards [(hs Y).coeFn_toLp,
      (THW018.compact_smooth_derivative_memLp U n
        (hf.comp (THW008.contDiff_append_left n k Y))
        (hc.comp_isClosedEmbedding (THW008.isClosedEmbedding_append_left n k Y)) p).coeFn_toLp]
      with X hX hX'
    exact hX.trans ((congrFun (THW008.derivative_append hf Y p) X).symm.trans hX'.symm)
  have h := config_pair_left U (derivative (n + k) f (Fin.castAdd k p.1,p.2))
    (THW018.compact_smooth_derivative_memLp U (n + k) hf hc _) hs v w
  simpa only [heq, compactJet] using h

theorem right_gradient_pair (U : Set Point) {n k : ℕ} (f : Config (n + k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (p : Direction k)
    (v : Scalar (.container U) n) (w : Scalar (.container U) k) :
    Integrable (fun X => inner ℂ ((rightTestJet U f hf hc X).2 p) w * v X)
      (configLaw (.container U) n) ∧
    inner ℂ ((compactJet U f hf hc).2 (Fin.natAdd n p.1, p.2))
      (THW079.tensorConfig (.container U) n k w v) =
      ∫ X, inner ℂ ((rightTestJet U f hf hc X).2 p) w * v X ∂configLaw (.container U) n := by
  let hs (X : Config n) : MemLp
      (fun Y => derivative (n + k) f (Fin.natAdd n p.1,p.2) (Fin.append X Y)) 2
      (configLaw (.container U) k) := by
    rw [← derivative_append_right hf X p]
    exact THW018.compact_smooth_derivative_memLp U k
      (hf.comp (contDiff_append_right n k X))
      (hc.comp_isClosedEmbedding (isClosedEmbedding_append_right n k X)) p
  have heq (X : Config n) : (hs X).toLp _ = (rightTestJet U f hf hc X).2 p := by
    apply Lp.ext
    filter_upwards [(hs X).coeFn_toLp,
      (THW018.compact_smooth_derivative_memLp U k
        (hf.comp (contDiff_append_right n k X))
        (hc.comp_isClosedEmbedding (isClosedEmbedding_append_right n k X)) p).coeFn_toLp]
      with Y hY hY'
    exact hY.trans ((congrFun (derivative_append_right hf X p) Y).symm.trans hY'.symm)
  have h := config_pair_right U (derivative (n + k) f (Fin.natAdd n p.1,p.2))
    (THW018.compact_smooth_derivative_memLp U (n + k) hf hc _) hs v w
  simpa only [heq, compactJet] using h

end SFLean.Full.W.RESID323
