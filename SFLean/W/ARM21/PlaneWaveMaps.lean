module

public import SFLean.Full.Contrib.ARM.Insertion
public import SFLean.W.THW036.Fiber
public import SFLean.W.THW079.Product
public import SFLean.W.THW007.Multiplier

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM21

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM
open SFLean.Full.Contrib.SUPT

theorem torus_pointLaw_finite (L : SFLean.Full.Defs.Paths.Length) :
    IsFiniteMeasure (pointLaw (.torus L)) :=
  ⟨by rw [THW051.torus_pointLaw_univ]; exact ENNReal.ofReal_lt_top⟩

theorem split_preserving (L : SFLean.Full.Defs.Paths.Length) (n : ℕ) :
    MeasurePreserving (fun Y : Config (n+1) => (Fin.tail Y, Y 0))
      (configLaw (.torus L) (n+1))
      ((configLaw (.torus L) n).prod (pointLaw (.torus L))) := by
  let := torus_pointLaw_finite L
  have hp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => pointLaw (.torus L)) 0
  convert Measure.measurePreserving_swap.comp hp using 1 <;> rfl

def tailLift (L : SFLean.Full.Defs.Paths.Length) (n : ℕ) :
    Scalar (.torus L) n →L[ℂ] Scalar (.torus L) (n+1) := by
  letI := torus_pointLaw_finite L
  letI : IsFiniteMeasure (configLaw (.torus L) n) := by
    dsimp only [configLaw]
    infer_instance
  let h : Lp ℂ 2 (pointLaw (.torus L)) := (memLp_const (1 : ℂ)).toLp _
  exact (Lp.compMeasurePreservingₗᵢ ℂ _ (split_preserving L n)).toContinuousLinearMap.comp
    (THW079.tensorRight h)

theorem tailLift_ae (L : SFLean.Full.Defs.Paths.Length) (n : ℕ)
    (u : Scalar (.torus L) n) :
    tailLift L n u =ᵐ[configLaw (.torus L) (n+1)] fun Y => u (Fin.tail Y) := by
  let := torus_pointLaw_finite L
  let : IsFiniteMeasure (configLaw (.torus L) n) := by
    dsimp only [configLaw]
    infer_instance
  let h : Lp ℂ 2 (pointLaw (.torus L)) := (memLp_const (1 : ℂ)).toLp _
  have hconst : h =ᵐ[pointLaw (.torus L)] fun _ => (1 : ℂ) :=
    (memLp_const (1 : ℂ)).coeFn_toLp
  have hprod : ∀ᵐ z : Config n × Point
      ∂(configLaw (.torus L) n).prod (pointLaw (.torus L)), h z.2 = 1 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hconst
  have ht := (split_preserving L n).quasiMeasurePreserving.tendsto_ae.eventually
    ((THW079.coe_tensorScalar u h).and hprod)
  filter_upwards [Lp.coeFn_compMeasurePreserving (THW079.tensorScalar u h)
    (split_preserving L n), ht] with Y hY htY
  change tailLift L n u Y = THW079.tensorScalar u h (Fin.tail Y, Y 0) at hY
  rw [hY, htY.1, htY.2, mul_one]

def phaseMultiplier (L : SFLean.Full.Defs.Paths.Length) (r : ℝ) (n : ℕ)
    (k : Point) (Y : Config (n+1)) : ℂ :=
  (normalizedOrbital (.torus L) r (THW051.torusOrbital L) (Fin.tail Y) (Y 0) : ℂ) *
    Complex.exp (Complex.I * ((∑ c, k c * Y 0 c : ℝ) : ℂ))

theorem phaseMultiplier_continuous (L : SFLean.Full.Defs.Paths.Length)
    (r : ℝ) (n : ℕ) (k : Point) : Continuous (phaseMultiplier L r n k) := by
  have ht : Continuous (Fin.tail : Config (n+1) → Config n) :=
    continuous_pi (fun i => continuous_apply i.succ)
  have ha := (THW036.continuous_normalizedOrbital (.torus L) r
    (THW051.torusOrbital L) (THW051.torusOrbital_valid L)).comp
      (ht.prodMk (continuous_apply 0))
  exact (Complex.continuous_ofReal.comp ha).mul
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (by fun_prop))))

theorem phaseMultiplier_bound (L : SFLean.Full.Defs.Paths.Length)
    (r : ℝ) (n : ℕ) (k : Point) (Y : Config (n+1)) :
    ‖phaseMultiplier L r n k Y‖ ≤ 2 / Real.sqrt (size (.torus L)) := by
  have hsq := THW036.normalizedOrbital_sq_le (.torus L) r
    (THW051.torusOrbital L) (Fin.tail Y) (Y 0)
  have hroot : 0 < Real.sqrt (size (.torus L)) :=
    Real.sqrt_pos.2 (THW051.torus_size_pos L)
  have hnorm : ‖Complex.exp (Complex.I * ((∑ c, k c * Y 0 c : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [phaseMultiplier, norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  change _ ≤ 2 / Real.sqrt (size (.torus L))
  change _ ≤ 4 * (Real.sqrt (size (.torus L)))⁻¹ ^ 2 at hsq
  have hbound : 0 ≤ 2 / Real.sqrt (size (.torus L)) :=
    div_nonneg (by norm_num) hroot.le
  have hs : (2 / Real.sqrt (size (.torus L))) ^ 2 =
      4 * (Real.sqrt (size (.torus L)))⁻¹ ^ 2 := by ring
  nlinarith [sq_abs (normalizedOrbital (.torus L) r
    (THW051.torusOrbital L) (Fin.tail Y) (Y 0))]

theorem phaseMultiplier_memLp (L : SFLean.Full.Defs.Paths.Length)
    (r : ℝ) (n : ℕ) (k : Point) :
    MemLp (phaseMultiplier L r n k) ∞ (configLaw (.torus L) (n+1)) :=
  memLp_top_of_bound (phaseMultiplier_continuous L r n k).aestronglyMeasurable
    (2 / Real.sqrt (size (.torus L)))
    (Filter.Eventually.of_forall (phaseMultiplier_bound L r n k))

def insertionMap (L : SFLean.Full.Defs.Paths.Length) (r : ℝ) (n : ℕ) (k : Point) :
    Scalar (.torus L) n →L[ℂ] Scalar (.torus L) (n+1) :=
  (THW007.multiplier _ (phaseMultiplier_memLp L r n k)).comp (tailLift L n)

theorem insertionMap_ae (L : SFLean.Full.Defs.Paths.Length) (r : ℝ)
    (n : ℕ) (k : Point) (u : Scalar (.torus L) n) :
    insertionMap L r n k u =ᵐ[configLaw (.torus L) (n+1)] fun Y =>
      u (Fin.tail Y) *
        (normalizedOrbital (.torus L) r (THW051.torusOrbital L) (Fin.tail Y) (Y 0) : ℂ) *
        Complex.exp (Complex.I * ((∑ c, k c * Y 0 c : ℝ) : ℂ)) := by
  filter_upwards [THW007.multiplier_ae _ (phaseMultiplier_memLp L r n k)
    (tailLift L n u), tailLift_ae L n u] with Y hm ht
  change insertionMap L r n k u Y = phaseMultiplier L r n k Y * tailLift L n u Y at hm
  rw [hm, ht, phaseMultiplier]
  ring

theorem PlaneWaveMapsStatement_holds : SFLean.Full.Contrib.ARM.PlaneWaveMapsStatement := by
  intro q _ j hj modes _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let f : FrameData (energyParameters q).geometry (n+1) :=
    ⟨modes, insertionMap (length q) (radius (energyParameters q)) n⟩
  refine ⟨f, rfl, ?_⟩
  intro m hm k _ u
  have hmn : m = n := by omega
  subst m
  exact insertionMap_ae (length q) (radius (energyParameters q)) n k u

end SFLean.Full.W.ARM21
