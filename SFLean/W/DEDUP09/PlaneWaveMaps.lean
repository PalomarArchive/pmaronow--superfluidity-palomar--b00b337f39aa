module

public import SFLean.Full.Contrib.DEDUP.Fourier
public import SFLean.W.THW036.Fiber
public import SFLean.W.THW079.Product
public import SFLean.W.THW008.Coordinates
public import SFLean.W.THW007.Multiplier

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP09

open SFLean.Full.Thermal.Energy

theorem split_preserving (g : Geometry) (n : ℕ) :
    MeasurePreserving (fun Y : Config (n+1) => (Fin.tail Y, Y 0))
      (configLaw g (n+1)) ((configLaw g n).prod (pointLaw g)) := by
  let := THW008.pointLaw_sigmaFinite g
  have hp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => pointLaw g) 0
  convert Measure.measurePreserving_swap.comp hp using 1 <;> rfl

theorem orbital_memLp (g : Geometry) (w : Orbital) (hw : orbitalValid g w) :
    MemLp (fun y => (w.value y : ℂ)) 2 (pointLaw g) := by
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp hw.1.continuous).aestronglyMeasurable).2
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    hw.2.2.1

/-- Tensor with the supplied orbital; this also works for infinite ambient measure. -/
def orbitalLift (g : Geometry) (n : ℕ) (w : Orbital) (hw : orbitalValid g w) :
    Scalar g n →L[ℂ] Scalar g (n+1) := by
  let := THW008.pointLaw_sigmaFinite g
  let := THW008.configLaw_sigmaFinite g n
  let h : Lp ℂ 2 (pointLaw g) := (orbital_memLp g w hw).toLp _
  exact (Lp.compMeasurePreservingₗᵢ ℂ _ (split_preserving g n)).toContinuousLinearMap.comp
    (THW079.tensorRight h)

theorem orbitalLift_ae (g : Geometry) (n : ℕ) (w : Orbital)
    (hw : orbitalValid g w) (u : Scalar g n) :
    orbitalLift g n w hw u =ᵐ[configLaw g (n+1)]
      fun Y => u (Fin.tail Y) * (w.value (Y 0) : ℂ) := by
  let := THW008.pointLaw_sigmaFinite g
  let := THW008.configLaw_sigmaFinite g n
  let h : Lp ℂ 2 (pointLaw g) := (orbital_memLp g w hw).toLp _
  have hc : h =ᵐ[pointLaw g] fun y => (w.value y : ℂ) :=
    (orbital_memLp g w hw).coeFn_toLp
  have hprod : ∀ᵐ z : Config n × Point
      ∂(configLaw g n).prod (pointLaw g), h z.2 = (w.value z.2 : ℂ) :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hc
  have ht := (split_preserving g n).quasiMeasurePreserving.tendsto_ae.eventually
    ((THW079.coe_tensorScalar u h).and hprod)
  filter_upwards [Lp.coeFn_compMeasurePreserving (THW079.tensorScalar u h)
    (split_preserving g n), ht] with Y hY htY
  change orbitalLift g n w hw u Y = THW079.tensorScalar u h (Fin.tail Y, Y 0) at hY
  rw [hY, htY.1, htY.2]

def phaseMultiplier (g : Geometry) (r : ℝ) (w : Orbital) (n : ℕ)
    (k : Point) (Y : Config (n+1)) : ℂ :=
  (THW036.minimumCutoff g r (Fin.tail Y) (Y 0) /
    max (Real.sqrt (fiberMass g r w (Fin.tail Y))) (1/2) : ℝ) *
    Complex.exp (Complex.I * ((∑ c, k c * Y 0 c : ℝ) : ℂ))

theorem phaseMultiplier_continuous (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) (n : ℕ) (k : Point) :
    Continuous (phaseMultiplier g r w n k) := by
  have ht : Continuous (Fin.tail : Config (n+1) → Config n) :=
    continuous_pi (fun i => continuous_apply i.succ)
  have ha := (THW036.continuous_minimumCutoff g r).comp
    (ht.prodMk (continuous_apply 0))
  have hd : Continuous (fun Y : Config (n+1) =>
      max (Real.sqrt (fiberMass g r w (Fin.tail Y))) (1/2)) :=
    ((Real.continuous_sqrt.comp
      (THW036.continuous_fiberMass g r w hw)).comp ht).max continuous_const
  have hdiv := ha.div hd (fun Y =>
    ne_of_gt (THW036.normalizedOrbital_denominator_pos g r w (Fin.tail Y)))
  exact (Complex.continuous_ofReal.comp hdiv).mul
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (by fun_prop))))

theorem phaseMultiplier_bound (g : Geometry) (r : ℝ) (w : Orbital)
    (n : ℕ) (k : Point) (Y : Config (n+1)) :
    ‖phaseMultiplier g r w n k Y‖ ≤ 2 := by
  have hd := THW036.normalizedOrbital_denominator_pos g r w (Fin.tail Y)
  have hhalf : (1/2 : ℝ) ≤
      max (Real.sqrt (fiberMass g r w (Fin.tail Y))) (1/2) := le_max_right _ _
  have hc := THW036.minimumCutoff_nonneg g r (Fin.tail Y) (Y 0)
  have hc1 := THW036.minimumCutoff_le_one g r (Fin.tail Y) (Y 0)
  have he : ‖Complex.exp (Complex.I * ((∑ c, k c * Y 0 c : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [phaseMultiplier, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hc hd.le)]
  apply (div_le_iff₀ hd).2
  linarith

theorem phaseMultiplier_memLp (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) (n : ℕ) (k : Point) :
    MemLp (phaseMultiplier g r w n k) ∞ (configLaw g (n+1)) :=
  memLp_top_of_bound (phaseMultiplier_continuous g r w hw n k).aestronglyMeasurable
    2 (Filter.Eventually.of_forall (phaseMultiplier_bound g r w n k))

def insertionMap (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) (n : ℕ) (k : Point) :
    Scalar g n →L[ℂ] Scalar g (n+1) :=
  (THW007.multiplier _ (phaseMultiplier_memLp g r w hw n k)).comp
    (orbitalLift g n w hw)

theorem insertionMap_ae (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) (n : ℕ) (k : Point) (u : Scalar g n) :
    insertionMap g r w hw n k u =ᵐ[configLaw g (n+1)] fun Y =>
      u (Fin.tail Y) * (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ) *
        Complex.exp (Complex.I * ((∑ c, k c * Y 0 c : ℝ) : ℂ)) := by
  filter_upwards [THW007.multiplier_ae _ (phaseMultiplier_memLp g r w hw n k)
    (orbitalLift g n w hw u), orbitalLift_ae g n w hw u] with Y hm ht
  change insertionMap g r w hw n k u Y =
    phaseMultiplier g r w n k Y * orbitalLift g n w hw u Y at hm
  rw [hm, ht, phaseMultiplier, normalizedOrbital,
    THW036.rawOrbital_eq_mul_minimumCutoff]
  push_cast
  ring

theorem PlaneWaveMapsStatement_holds :
    SFLean.Full.Contrib.DEDUP.PlaneWaveMapsStatement := by
  intro p _ j hj modes _ w hw _ _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let f : FrameData p.geometry (n+1) :=
    ⟨modes, insertionMap p.geometry (radius p) w hw n⟩
  refine ⟨f, rfl, ?_⟩
  intro m hm k _ u
  have hmn : m = n := by omega
  subst m
  exact insertionMap_ae p.geometry (radius p) w hw n k u

end SFLean.Full.W.DEDUP09
