module

public import SFLean.W.AMM13.Geometry
public import OAI.Analysis.HardSphere.Bridges.NormalizedPrefix
public import OAI.Analysis.HardSphere.Bridges.ReverseTime

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AMM13

def mid : Time := ⟨1/2, by norm_num⟩

def splitCoordinates (f : Fin 3 → C(Time, ℝ)) :
    (Fin 3 → C(Time, ℝ)) × (Fin 3 → C(Time, ℝ)) :=
  (fun c => OAI.HardSphere.Wiener.normalizedPrefix mid (f c),
    fun c => OAI.HardSphere.Wiener.reverseIncrements
      (OAI.HardSphere.Wiener.normalizedSuffix mid (f c)))

theorem splitCoordinates_preserving :
    MeasurePreserving splitCoordinates AFC.coordinateLaw
      (AFC.coordinateLaw.prod AFC.coordinateLaw) := by
  have hscalar : MeasurePreserving (fun f : C(Time, ℝ) =>
      (OAI.HardSphere.Wiener.normalizedPrefix mid f,
        OAI.HardSphere.Wiener.reverseIncrements (OAI.HardSphere.Wiener.normalizedSuffix mid f)))
      OAI.HardSphere.Wiener.wiener
      (OAI.HardSphere.Wiener.wiener.prod OAI.HardSphere.Wiener.wiener) :=
    ((MeasurePreserving.id OAI.HardSphere.Wiener.wiener).prod
      OAI.HardSphere.Wiener.reverseIncrements_preserving).comp
        (OAI.HardSphere.Wiener.normalized_split_preserving mid (by norm_num [mid]) (by norm_num [mid]))
  have h : MeasurePreserving (fun f : Fin 3 → C(Time, ℝ) =>
      fun c => (OAI.HardSphere.Wiener.normalizedPrefix mid (f c),
        OAI.HardSphere.Wiener.reverseIncrements
          (OAI.HardSphere.Wiener.normalizedSuffix mid (f c))))
      AFC.coordinateLaw (Measure.pi fun _ : Fin 3 =>
        OAI.HardSphere.Wiener.wiener.prod OAI.HardSphere.Wiener.wiener) := by
    refine ⟨by fun_prop, ?_⟩
    change (Measure.pi fun _ : Fin 3 => OAI.HardSphere.Wiener.wiener).map _ = _
    rw [Measure.pi_map_pi (fun _ => hscalar.measurable.aemeasurable)]
    simp_rw [hscalar.map_eq]
  exact (measurePreserving_arrowProdEquivProdArrow C(Time, ℝ) C(Time, ℝ) (Fin 3)
    (fun _ => OAI.HardSphere.Wiener.wiener) (fun _ => OAI.HardSphere.Wiener.wiener)).comp h

theorem half_sqrt_scale (t : ℝ) (ht : 0 < t) :
    Real.sqrt (2*t)*(Real.sqrt (1/2:ℝ))⁻¹ = Real.sqrt (4*t) := by
  have he : Real.sqrt (4*t)*Real.sqrt (1/2:ℝ) = Real.sqrt (2*t) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [← he, mul_assoc, mul_inv_cancel₀ (by positivity : Real.sqrt (1/2:ℝ) ≠ 0), mul_one]

theorem left_assemble (t : ℝ) (ht : 0 < t) (y : R3) (f : Fin 3 → C(Time, ℝ)) :
    left (AFC.assemble (2*t) y f) = AFC.assemble t y (splitCoordinates f).1 := by
  ext a c
  change y c + Real.sqrt (2*(2*t))*f c (leftTime a) =
    y c + Real.sqrt (2*t)*((Real.sqrt (mid.val))⁻¹*
      f c (OAI.HardSphere.Wiener.prefixTime mid a))
  have ha : OAI.HardSphere.Wiener.prefixTime mid a = leftTime a := by
    apply Subtype.ext
    change (1/2:ℝ)*a.val = a.val/2
    ring
  rw [ha, show 2*(2*t) = 4*t by ring]
  change y c + Real.sqrt (4*t)*f c (leftTime a) =
    y c + Real.sqrt (2*t)*((Real.sqrt (1/2:ℝ))⁻¹*f c (leftTime a))
  rw [← mul_assoc (Real.sqrt (2*t)), half_sqrt_scale t ht]

theorem right_assemble (t : ℝ) (ht : 0 < t) (y : R3) (f : Fin 3 → C(Time, ℝ)) :
    right (AFC.assemble (2*t) y f) =
      Contrib.AMM13.translate (Real.sqrt (4*t) • WithLp.toLp 2 (fun c => f c oneTime))
        (AFC.assemble t y (splitCoordinates f).2) := by
  ext a c
  change y c + Real.sqrt (2*(2*t))*f c (rightTime a) =
    Real.sqrt (4*t)*f c oneTime + (y c + Real.sqrt (2*t)*
      (OAI.HardSphere.Wiener.reverseIncrements
        (OAI.HardSphere.Wiener.normalizedSuffix mid (f c))) a)
  simp only [OAI.HardSphere.Wiener.reverseIncrements_apply,
    OAI.HardSphere.Wiener.normalizedSuffix, ContinuousLinearMap.smul_apply,
    ContinuousMap.smul_apply, OAI.HardSphere.Wiener.suffixMap_apply, smul_eq_mul]
  have ha : OAI.HardSphere.Wiener.suffixTime mid
      (OAI.HardSphere.Wiener.reverseTime a) = rightTime a := by
    apply Subtype.ext
    change (1/2:ℝ)+(1-1/2)*(1-a.val) = 1-a.val/2
    ring
  have h1 : OAI.HardSphere.Wiener.suffixTime mid 1 = oneTime := by
    apply Subtype.ext
    norm_num [OAI.HardSphere.Wiener.suffixTime, mid, oneTime]
  rw [ha, h1, show 2*(2*t) = 4*t by ring]
  rw [show 1-mid.val = (1/2:ℝ) by norm_num [mid]]
  change y c + Real.sqrt (4*t)*f c (rightTime a) =
    Real.sqrt (4*t)*f c oneTime + (y c + Real.sqrt (2*t)*
      ((Real.sqrt (1/2:ℝ))⁻¹*(f c (rightTime a)-f c mid) -
        (Real.sqrt (1/2:ℝ))⁻¹*(f c oneTime-f c mid)))
  rw [← mul_sub, ← mul_assoc (Real.sqrt (2*t)), half_sqrt_scale t ht]
  ring

theorem MotionHalfProductStatement_holds : MotionHalfProductStatement := by
  intro t y B ht hB hinv
  letI : IsProbabilityMeasure AFC.coordinateLaw := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin 3 => OAI.HardSphere.Wiener.wiener)
    infer_instance
  have hleft : Continuous left := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : SinglePath × Time => p.1 (leftTime p.2))
    fun_prop
  have hright : Continuous right := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : SinglePath × Time => p.1 (rightTime p.2))
    fun_prop
  have hE : MeasurableSet {w : SinglePath | left w ∈ B ∧ right w ∈ B} :=
    (hB.preimage hleft.measurable).inter (hB.preimage hright.measurable)
  let A : Set (Fin 3 → C(Time, ℝ)) := (AFC.assemble t y) ⁻¹' B
  have hA : MeasurableSet A := hB.preimage (AFC.assemble_continuous t y).measurable
  calc
    _ = AFC.coordinateLaw (splitCoordinates ⁻¹' (A ×ˢ A)) := by
      rw [AFC.motion_coordinate, Measure.map_apply (AFC.assemble_continuous _ _).measurable hE]
      congr 1
      ext f
      simp only [mem_preimage, mem_setOf_eq, mem_prod, A, left_assemble t ht,
        right_assemble t ht]
      rw [hinv]
    _ = (AFC.coordinateLaw.prod AFC.coordinateLaw) (A ×ˢ A) :=
      splitCoordinates_preserving.measure_preimage (hA.prod hA).nullMeasurableSet
    _ = (AFC.coordinateLaw A)^2 := by rw [Measure.prod_prod, pow_two]
    _ = _ := by
      rw [AFC.motion_coordinate, Measure.map_apply (AFC.assemble_continuous t y).measurable hB]

end SFLean.Full.W.AMM13
