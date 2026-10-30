module

public import SFLean.Full.Area.MomentNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW011
open SFLean.Full.Defs.Paths SFLean.Full.Area

def scalarStep (s u : Time) (ω : Noise) : ℝ := bridge ω u - bridge ω s

lemma scalarStep_memLp (s u : Time) : MemLp (scalarStep s u) 2 noiseLaw :=
  (OAIBridge.bridge_covariance u u).1.sub (OAIBridge.bridge_covariance s s).1

lemma scalarStep_mean (s u : Time) : (∫ ω, scalarStep s u ω ∂noiseLaw) = 0 := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  unfold scalarStep
  rw [integral_sub ((OAIBridge.bridge_covariance u u).1.integrable (by norm_num))
    ((OAIBridge.bridge_covariance s s).1.integrable (by norm_num)),
    (OAIBridge.bridge_covariance u u).2.1, (OAIBridge.bridge_covariance s s).2.1,
    sub_self]

lemma scalarStep_second (s u : Time) (hsu : s.val ≤ u.val) :
    (∫ ω, scalarStep s u ω * scalarStep s u ω ∂noiseLaw) =
      (u.val - s.val) - (u.val - s.val)^2 := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have hc := ProbabilityTheory.covariance_fun_sub_fun_sub
    (OAIBridge.bridge_covariance u u).1 (OAIBridge.bridge_covariance s s).1
    (OAIBridge.bridge_covariance u u).1 (OAIBridge.bridge_covariance s s).1
  rw [(OAIBridge.bridge_covariance u u).2.2, (OAIBridge.bridge_covariance u s).2.2,
    (OAIBridge.bridge_covariance s u).2.2, (OAIBridge.bridge_covariance s s).2.2,
    min_self, min_self, min_eq_right hsu, min_eq_left hsu] at hc
  have hr := ProbabilityTheory.covariance_eq_sub
    (scalarStep_memLp s u) (scalarStep_memLp s u)
  rw [scalarStep_mean, zero_mul, sub_zero] at hr
  simp only [Pi.mul_apply] at hr
  rw [← hr]
  change ProbabilityTheory.covariance (fun ω => bridge ω u - bridge ω s)
    (fun ω => bridge ω u - bridge ω s) noiseLaw = _
  rw [hc]
  ring

def coordinateStep (s u : Time) (i : Fin 3) (ω : Direction 1 → Noise) : ℝ :=
  scalarStep s u (ω (0, i))

lemma coordinateStep_memLp (s u : Time) (i : Fin 3) :
    MemLp (coordinateStep s u i) 2 (independentNoise 1) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  exact (scalarStep_memLp s u).comp_measurePreserving
    (measurePreserving_eval (fun _ : Direction 1 => noiseLaw) (0, i))

lemma coordinateStep_mean (s u : Time) (i : Fin 3) :
    (∫ ω, coordinateStep s u i ω ∂independentNoise 1) = 0 := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  exact (integral_comp_eval (scalarStep_memLp s u).aestronglyMeasurable).trans
    (scalarStep_mean s u)

lemma coordinateStep_product (s u : Time) (hsu : s.val ≤ u.val) (i j : Fin 3) :
    (∫ ω, coordinateStep s u i ω * coordinateStep s u j ω ∂independentNoise 1) =
      ((u.val - s.val) - (u.val - s.val)^2) * delta i j := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  by_cases hij : i = j
  · subst j
    rw [delta, ite_eq_left rfl, mul_one]
    exact (integral_comp_eval (μ := fun _ : Direction 1 => noiseLaw) (i := (0, i))
      ((scalarStep_memLp s u).integrable_mul (scalarStep_memLp s u)).aestronglyMeasurable).trans
      (scalarStep_second s u hsu)
  · rw [delta, ite_eq_right hij, mul_zero]
    have hi := ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Direction 1 => noiseLaw) (X := fun _ => scalarStep s u)
      (fun _ => (scalarStep_memLp s u).aemeasurable)
    have hind := hi.indepFun (show (0, i) ≠ (0, j) from fun h => hij (congrArg Prod.snd h))
    have hc := hind.integral_mul_eq_mul_integral
      (coordinateStep_memLp s u i).aestronglyMeasurable
      (coordinateStep_memLp s u j).aestronglyMeasurable
    change (∫ ω, coordinateStep s u i ω * coordinateStep s u j ω ∂independentNoise 1) =
      (∫ ω, coordinateStep s u i ω ∂independentNoise 1) *
      (∫ ω, coordinateStep s u j ω ∂independentNoise 1) at hc
    rw [coordinateStep_mean, coordinateStep_mean, zero_mul] at hc
    exact hc

lemma affine_product_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf0 : (∫ ω, f ω ∂μ) = 0) (hg0 : (∫ ω, g ω ∂μ) = 0)
    (a b c : ℝ) :
    (∫ ω, (a + c*f ω)*(b + c*g ω) ∂μ) =
      a*b + c^2*(∫ ω, f ω*g ω ∂μ) := by
  have hcf := (hf.const_mul c).integrable (by norm_num)
  have hcg := (hg.const_mul c).integrable (by norm_num)
  have hmf : (∫ ω, a + c*f ω ∂μ) = a := by
    rw [integral_add (integrable_const a) hcf, integral_const_mul, hf0]
    simp
  have hmg : (∫ ω, b + c*g ω ∂μ) = b := by
    rw [integral_add (integrable_const b) hcg, integral_const_mul, hg0]
    simp
  have hc := ProbabilityTheory.covariance_eq_sub
    (X := fun ω => a + c*f ω) (Y := fun ω => b + c*g ω)
    ((memLp_const a).add (hf.const_mul c)) ((memLp_const b).add (hg.const_mul c))
  rw [ProbabilityTheory.covariance_const_add_left hcf,
    ProbabilityTheory.covariance_const_add_right hcg,
    ProbabilityTheory.covariance_const_mul_left,
    ProbabilityTheory.covariance_const_mul_right,
    ProbabilityTheory.covariance_eq_sub hf hg, hf0, hg0, zero_mul, sub_zero,
    hmf, hmg] at hc
  simp only [Pi.mul_apply] at hc
  linarith only [hc]

def bridgeRealization (t : Duration) (X d : R3) (ω : Direction 1 → Noise) : Path :=
  containerParticlePath 1 (euclideanPaths 1 t (fun _ => X) (fun _ => X+d) ω) 0

lemma measurable_particlePath :
    Measurable (fun z : ContainerPath 1 => containerParticlePath 1 z 0) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath 1 × Time => p.1 p.2 0)
  fun_prop

lemma measurable_bridgeRealization (t : Duration) (X d : R3) :
    Measurable (bridgeRealization t X d) :=
  measurable_particlePath.comp (measurable_euclideanPaths 1 t (fun _ => X) (fun _ => X+d))

lemma singleBridge_realization (t : Duration) (X d : R3) :
    singleBridge t X (X+d) = (independentNoise 1).map (bridgeRealization t X d) := by
  unfold singleBridge normalizedEuclideanBridge
  rw [Measure.map_map measurable_particlePath
    (measurable_euclideanPaths 1 t (fun _ => X) (fun _ => X+d))]
  rfl

lemma realization_difference (t : Duration) (X d : R3) (s u : Time)
    (ω : Direction 1 → Noise) (i : Fin 3) :
    (bridgeRealization t X d ω u - bridgeRealization t X d ω s) i =
      (u.val-s.val)*d i + Real.sqrt (2*t.val)*coordinateStep s u i ω := by
  change (X i + u.val*((X+d) i-X i) + Real.sqrt (2*t.val)*bridge (ω (0,i)) u) -
    (X i + s.val*((X+d) i-X i) + Real.sqrt (2*t.val)*bridge (ω (0,i)) s) = _
  simp only [PiLp.add_apply, coordinateStep, scalarStep]
  ring

lemma bridge_difference_memLp (t : Duration) (X d : R3) (s u : Time) :
    MemLp (fun x : Path => x u - x s) 2 (singleBridge t X (X+d)) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise 1) := by unfold independentNoise; infer_instance
  apply MemLp.of_eval_piLp
  intro i
  rw [singleBridge_realization]
  apply (memLp_map_measure_iff
    (show Continuous (fun x : Path => (x u - x s) i) from by fun_prop).aestronglyMeasurable
    (measurable_bridgeRealization t X d).aemeasurable).2
  change MemLp (fun ω => (bridgeRealization t X d ω u - bridgeRealization t X d ω s) i)
    2 (independentNoise 1)
  simp_rw [realization_difference]
  exact (memLp_const ((u.val-s.val)*d i)).add
    ((coordinateStep_memLp s u i).const_mul (Real.sqrt (2*t.val)))

lemma bridge_difference_product (t : Duration) (X d : R3) (s u : Time)
    (hsu : s.val ≤ u.val) (i j : Fin 3) :
    (∫ x, (x u - x s) i * (x u - x s) j ∂singleBridge t X (X+d)) =
      (u.val-s.val)^2*d i*d j +
        2*t.val*((u.val-s.val)-(u.val-s.val)^2)*delta i j := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise 1) := by unfold independentNoise; infer_instance
  rw [singleBridge_realization, integral_map (measurable_bridgeRealization t X d).aemeasurable
    (show Continuous (fun x : Path => (x u-x s) i*(x u-x s) j) from by fun_prop).aestronglyMeasurable]
  simp_rw [realization_difference]
  rw [affine_product_integral (coordinateStep_memLp s u i) (coordinateStep_memLp s u j)
    (coordinateStep_mean s u i) (coordinateStep_mean s u j),
    coordinateStep_product s u hsu, Real.sq_sqrt (by linarith [t.property])]
  ring

lemma meshTime_value (m k : ℕ) (hk : k ≤ 2^m) :
    (meshTime m k).val = (k : ℝ)/(2 : ℝ)^m := by
  change min 1 ((k : ℝ)/(2 : ℝ)^m) = _
  apply min_eq_right
  apply (div_le_one (by positivity : 0 < (2 : ℝ)^m)).2
  exact_mod_cast hk

lemma meshTime_gap (m : ℕ) (k : Fin (2^m)) :
    (meshTime m (k.val+1)).val - (meshTime m k.val).val = (1/2 : ℝ)^m := by
  rw [meshTime_value m (k.val+1) (by omega), meshTime_value m k.val (by omega)]
  calc
    ((k.val+1 : ℕ) : ℝ)/(2 : ℝ)^m - (k.val : ℝ)/(2 : ℝ)^m = 1/(2 : ℝ)^m := by
      push_cast
      ring
    _ = (1/2 : ℝ)^m := by rw [div_pow, one_pow]

theorem BridgeChordMomentsStatement_holds : SFLean.Full.Area.BridgeChordMomentsStatement := by
  intro t X d m k
  refine ⟨bridge_difference_memLp t X d (meshTime m k.val) (meshTime m (k.val+1)), ?_⟩
  intro i j
  have hgap := meshTime_gap m k
  have hsu : (meshTime m k.val).val ≤ (meshTime m (k.val+1)).val := by
    have hpos : 0 ≤ (1/2 : ℝ)^m := by positivity
    linarith
  have hsquare : ((1/2 : ℝ)^m)^2 = (1/4 : ℝ)^m := by
    rw [pow_two, ← mul_pow]
    norm_num
  have h := bridge_difference_product t X d (meshTime m k.val)
    (meshTime m (k.val+1)) hsu i j
  rw [hgap, hsquare] at h
  exact h

end SFLean.Full.W.ARW011
