module

public import SFLean.W.UFK03S.PrefixContinuity
public import SFLean.Full.Contrib.UFK03S.KernelWiener
public import OAI.Analysis.HardSphere.Bridges.BridgeMoment

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK03S

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def prefixCoordinates (u : Time) (w : Coordinates ι) : Coordinates ι :=
  fun i => OAI.HardSphere.Wiener.prefixMap u (w i)

def scaleCoordinates (u : Time) (w : Coordinates ι) : Coordinates ι :=
  fun i => Real.sqrt u.val • w i

theorem prefixCoordinates_law (u : Time) :
    (coordinateLaw ι).map (prefixCoordinates u) =
      (coordinateLaw ι).map (scaleCoordinates u) := by
  letI := coordinateLaw_probability (ι := ι)
  unfold coordinateLaw prefixCoordinates scaleCoordinates
  rw [Measure.pi_map_pi (fun _ => (OAI.HardSphere.Wiener.prefixMap u).continuous.measurable.aemeasurable),
    Measure.pi_map_pi (fun _ => (by fun_prop : Continuous
      (fun w : C(Time, ℝ) => Real.sqrt u.val • w)).measurable.aemeasurable)]
  exact congrArg Measure.pi (funext fun _ => OAI.HardSphere.Wiener.prefix_wiener_law u)

theorem sample_prefix_law (u : Time) :
    (sampleLaw ι).map (fun p => (p.1, prefixCoordinates u p.2)) =
      (sampleLaw ι).map (fun p => (p.1, scaleCoordinates u p.2)) := by
  letI := coordinateLaw_probability (ι := ι)
  letI := euclideanLaw_sFinite (ι := ι)
  have hp : Measurable (prefixCoordinates (ι := ι) u) := by unfold prefixCoordinates; fun_prop
  have hs : Measurable (scaleCoordinates (ι := ι) u) := by unfold scaleCoordinates; fun_prop
  unfold sampleLaw
  change Measure.map (Prod.map id (prefixCoordinates u)) _ =
    Measure.map (Prod.map id (scaleCoordinates u)) _
  rw [← Measure.map_prod_map _ _ measurable_id hp, ← Measure.map_prod_map _ _ measurable_id hs,
    prefixCoordinates_law]

theorem motion_prefix (T : ℝ) (u : Time) (p : Sample ι) :
    motion T (p.1, prefixCoordinates u p.2) = prefixPath (motion T p) u := by
  ext s i
  rfl

theorem motion_scale (T : ℝ) (hT : 0 ≤ T) (u : Time) (p : Sample ι) :
    motion T (p.1, scaleCoordinates u p.2) = motion (T * u.val) p := by
  have hs : Real.sqrt (2 * T) * Real.sqrt u.val = Real.sqrt (2 * (T * u.val)) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * T)]
    congr 1
    ring
  ext s i
  change p.1 i + Real.sqrt (2 * T) * (Real.sqrt u.val * p.2 i s) =
    p.1 i + Real.sqrt (2 * (T * u.val)) * p.2 i s
  rw [← mul_assoc, hs]

def pathIntegrand (G : Set (Euclidean ι)) (f g : Euclidean ι → ℂ)
    (x : Euclidean ι) (γ : C(Time, Euclidean ι)) : ℂ :=
  star (g x) * {γ | UFK04.pathStaysIn G γ}.indicator (fun γ => f (γ oneTime)) γ

theorem pathIntegrand_measurable (G : Set (Euclidean ι)) (hG : IsOpen G)
    (f g : EuclideanL2 ι) : Measurable
      (fun p : Euclidean ι × C(Time, Euclidean ι) => pathIntegrand G f g p.1 p.2) := by
  apply (Complex.continuous_conj.measurable.comp
    ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul
  exact ((((Lp.stronglyMeasurable f).measurable.comp
    (ContinuousMap.measurable_eval oneTime)).indicator
    (UFK04.pathStaysIn_isOpen hG).measurableSet).comp measurable_snd)

theorem killed_inner_eq_integral (G : Set (Euclidean ι)) (hG : IsOpen G)
    (t : ℝ) (f g : EuclideanL2 ι) :
    inner ℂ (pullStart g) (survivalMultiplier G hG t (pullEnd t f)) =
      ∫ p, pathIntegrand G f g p.1 (motion t p) ∂sampleLaw ι := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pullStart_ae g, pullEnd_ae t f,
    survivalMultiplier_ae G hG t (pullEnd t f)] with p hs he hm
  rw [RCLike.inner_apply, hs, hm]
  by_cases hp : p ∈ survival G t
  · simp only [indicator_of_mem hp]
    rw [he]
    simp only [pathIntegrand, show UFK04.pathStaysIn G (motion t p) from hp,
      mem_setOf_eq, indicator_of_mem, endpoint, starRingEnd_apply]
    ring
  · simp only [indicator_of_notMem hp, mul_zero]
    simp [pathIntegrand, show ¬UFK04.pathStaysIn G (motion t p) from hp]

theorem prefix_inner_eq_integral (G : Set (Euclidean ι)) (hG : IsOpen G)
    (T : ℝ) (u : Time) (f g : EuclideanL2 ι) :
    inner ℂ (pullStart g) (prefixMultiplier G hG T u (pullAt T u f)) =
      ∫ p, pathIntegrand G f g p.1 (prefixPath (motion T p) u) ∂sampleLaw ι := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pullStart_ae g, pullAt_ae T u f,
    FKW2.indicatorL2_ae _ _ (prefixSurvival_measurable G hG T u) (pullAt T u f)]
    with p hs he hm
  rw [RCLike.inner_apply]
  simp only [starRingEnd_apply]
  rw [mul_comm]
  change star ((pullStart g) p) *
    (FKW2.indicatorL2 _ _ (prefixSurvival_measurable G hG T u) (pullAt T u f)) p = _
  rw [hs, hm]
  by_cases hp : p ∈ prefixSurvival G T u
  · rw [indicator_of_mem hp, he]
    have hh : UFK04.pathStaysIn G (prefixPath (motion T p) u) := hp
    have htime : OAI.HardSphere.Wiener.prefixTime u oneTime = u := by
      apply Subtype.ext
      change u.val * 1 = u.val
      ring
    rw [pathIntegrand, indicator_of_mem hh]
    simp only [endpointAt, prefixPath, ContinuousMap.comp_apply, htime]
  · rw [indicator_of_notMem hp, mul_zero]
    have hh : ¬UFK04.pathStaysIn G (prefixPath (motion T p) u) := hp
    rw [pathIntegrand, indicator_of_notMem hh, mul_zero]

theorem killed_inner_eq_prefix (G : Set (Euclidean ι)) (hG : IsOpen G)
    (T : ℝ) (hT : 0 ≤ T) (u : Time) (f g : EuclideanL2 ι) :
    inner ℂ (pullStart g) (survivalMultiplier G hG (T * u.val) (pullEnd (T * u.val) f)) =
      inner ℂ (pullStart g) (prefixMultiplier G hG T u (pullAt T u f)) := by
  let F (p : Sample ι) := pathIntegrand G f g p.1 (motion T p)
  have hF : AEStronglyMeasurable F (sampleLaw ι |>.map
      (fun p => (p.1, prefixCoordinates u p.2))) := by
    apply Measurable.aestronglyMeasurable
    exact (pathIntegrand_measurable G hG f g).comp
      (measurable_fst.prodMk (motion_continuous T).measurable)
  have hprefix : Measurable (fun p : Sample ι => (p.1, prefixCoordinates u p.2)) := by
    unfold prefixCoordinates
    fun_prop
  have hscale : Measurable (fun p : Sample ι => (p.1, scaleCoordinates u p.2)) := by
    unfold scaleCoordinates
    fun_prop
  have hFs : AEStronglyMeasurable F (sampleLaw ι |>.map
      (fun p => (p.1, scaleCoordinates u p.2))) := by
    rw [← sample_prefix_law]
    exact hF
  rw [killed_inner_eq_integral, prefix_inner_eq_integral]
  calc
    _ = ∫ p, F (p.1, scaleCoordinates u p.2) ∂sampleLaw ι := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        dsimp only [F]
        rw [motion_scale T hT]
    _ = ∫ p, F p ∂((sampleLaw ι).map (fun p => (p.1, scaleCoordinates u p.2))) :=
      (integral_map hscale.aemeasurable hFs).symm
    _ = ∫ p, F p ∂((sampleLaw ι).map (fun p => (p.1, prefixCoordinates u p.2))) := by
      rw [sample_prefix_law]
    _ = _ := by
      rw [integral_map hprefix.aemeasurable hF]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        dsimp only [F]
        rw [motion_prefix]

end SFLean.Full.W.UFK03S
