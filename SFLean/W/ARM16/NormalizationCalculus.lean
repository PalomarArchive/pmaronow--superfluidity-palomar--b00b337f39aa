module

public import SFLean.W.ARM16.FiberCalculus
public import SFLean.W.NIX040.Projection
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM16

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

theorem derivative_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f z : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hz : DifferentiableAt ℝ z x)
    (hm : 3/4 ≤ z x) (e : E) :
    Real.sqrt (z x) * fderiv ℝ (fun t => f t / max (Real.sqrt (z t)) (1/2)) x e =
      fderiv ℝ f x e-f x/(2*z x)*fderiv ℝ z x e := by
  have hz0 : 0 < z x := by linarith
  have hs0 : 0 < Real.sqrt (z x) := Real.sqrt_pos.mpr hz0
  have he : (fun t => f t / max (Real.sqrt (z t)) (1/2)) =ᶠ[𝓝 x]
      (f * fun t => (Real.sqrt (z t))⁻¹) := by
    filter_upwards [hz.continuousAt.eventually (Ioi_mem_nhds (show (1/4 : ℝ) < z x by linarith))]
      with t ht
    have hs : (1/2 : ℝ) ≤ Real.sqrt (z t) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ z t by linarith), Real.sqrt_nonneg (z t)]
    rw [max_eq_left hs]
    rfl
  have hi := (hasDerivAt_inv hs0.ne').comp_hasFDerivAt x (hz.hasFDerivAt.sqrt hz0.ne')
  have hd := congrArg (fun D : E →L[ℝ] ℝ => D e)
    ((hf.hasFDerivAt.mul hi).congr_of_eventuallyEq he).fderiv
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_def] at hd
  rw [hd]
  field_simp
  rw [Real.sq_sqrt hz0.le]
  ring

def tailMap (j : ℕ) : Config (j+1) →L[ℝ] Config j :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.succ)

theorem tailMap_apply {j : ℕ} (Y : Config (j+1)) : tailMap j Y = Fin.tail Y := rfl

theorem derivative_normalized_raw {j : ℕ} (L : OAI.HardSphere.Length)
    (r : ℝ) (w : Orbital) (X : Config j) (y : Point)
    (hf : DifferentiableAt ℝ (rawFunction L r w) (Fin.cons y X))
    (hz : DifferentiableAt ℝ (fiberMass (.torus L) r w) X)
    (hm : 3/4 ≤ fiberMass (.torus L) r w X) (p : Direction (j+1)) :
    Real.sqrt (fiberMass (.torus L) r w X) *
      fderiv ℝ (normalizedFunction L r w) (Fin.cons y X)
        (Pi.single p.1 (Pi.single p.2 1)) =
      fderiv ℝ (rawFunction L r w) (Fin.cons y X) (Pi.single p.1 (Pi.single p.2 1)) -
        rawOrbital (.torus L) r w X y/(2*fiberMass (.torus L) r w X) *
          fderiv ℝ (fiberMass (.torus L) r w) X
            (Fin.tail (Pi.single p.1 (Pi.single p.2 1) : Config (j+1))) := by
  have hzt := hz.hasFDerivAt.comp (Fin.cons y X) (tailMap j).hasFDerivAt
  have h := derivative_normalize hf hzt.differentiableAt hm (Pi.single p.1 (Pi.single p.2 1))
  rw [hzt.fderiv] at h
  exact h

end SFLean.Full.W.ARM16
