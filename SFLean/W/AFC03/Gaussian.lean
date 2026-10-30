module

public import SFLean.W.AFC.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC03
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open SFLean.Full.W.AFC

theorem coordinate_gaussian : HasGaussianLaw id coordinateLaw := by
  let : IsProbabilityMeasure wiener := by
    change IsProbabilityMeasure OAI.HardSphere.Wiener.wiener
    infer_instance
  let : IsGaussian wiener := by
    change IsGaussian OAI.HardSphere.Wiener.wiener
    infer_instance
  have h (c : Fin 3) : HasGaussianLaw (fun f : Fin 3 → C(Time, ℝ) => f c)
      coordinateLaw := by
    constructor
    · exact (measurable_pi_apply c).aemeasurable
    · change IsGaussian ((Measure.pi fun _ : Fin 3 => wiener).map (fun f => f c))
      rw [(measurePreserving_eval (fun _ : Fin 3 => wiener) c).map_eq]
      infer_instance
  exact iIndepFun.hasGaussianLaw h
    (iIndepFun_pi (X := fun _ : Fin 3 => id) (fun _ => aemeasurable_id))

theorem coordinate_covariance (c d : Fin 3) (s t : Time) :
    cov[fun f : Fin 3 → C(Time, ℝ) => f c s,
      fun f : Fin 3 → C(Time, ℝ) => f d t; coordinateLaw] =
        if c = d then min (s : ℝ) (t : ℝ) else 0 := by
  let : IsProbabilityMeasure wiener := by
    change IsProbabilityMeasure OAI.HardSphere.Wiener.wiener
    infer_instance
  by_cases h : c = d
  · subst d
    rw [ite_eq_left rfl]
    have hmap := covariance_map_fun (μ := coordinateLaw)
      (X := fun f : C(Time, ℝ) => f s) (Y := fun f : C(Time, ℝ) => f t)
      (ContinuousMap.measurable_eval s).aestronglyMeasurable
      (ContinuousMap.measurable_eval t).aestronglyMeasurable
      (measurable_pi_apply c).aemeasurable
    simp only [coordinateLaw,
      (measurePreserving_eval (fun _ : Fin 3 => wiener) c).map_eq] at hmap
    unfold coordinateLaw
    rw [← hmap]
    change cov[fun f : C(Time, ℝ) => f s, fun f => f t;
      OAI.HardSphere.Wiener.law.map OAI.HardSphere.Wiener.path] = _
    rw [covariance_map_fun (ContinuousMap.measurable_eval s).aestronglyMeasurable
      (ContinuousMap.measurable_eval t).aestronglyMeasurable
      OAI.HardSphere.Wiener.measurable_path.aemeasurable]
    exact OAI.HardSphere.Wiener.path_covariance s t
  · rw [ite_eq_right h]
    have hi := (iIndepFun_pi (μ := fun _ : Fin 3 => wiener)
      (X := fun _ : Fin 3 => id) (fun _ => aemeasurable_id)).indepFun h
    exact (hi.comp (ContinuousMap.measurable_eval s)
      (ContinuousMap.measurable_eval t)).covariance_eq_zero
      (coordinate_gaussian.map ((ContinuousMap.evalCLM ℝ s).comp
        (ContinuousLinearMap.proj c))).memLp_two
      (coordinate_gaussian.map ((ContinuousMap.evalCLM ℝ t).comp
        (ContinuousLinearMap.proj d))).memLp_two

def gridTime (n : ℕ) (j : Fin n) (s : Time) : Time :=
  intervalTime ((j : ℝ) / n) (((j : ℝ) + 1) / n) s

theorem gridTime_val (n : ℕ) (j : Fin n) (s : Time) :
    (gridTime n j s : ℝ) = ((j : ℝ) + s.val) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have h0 : 0 ≤ ((j : ℝ) + s.val) / n :=
    div_nonneg (add_nonneg (Nat.cast_nonneg _) s.property.1) hn.le
  have h1 : ((j : ℝ) + s.val) / n ≤ 1 :=
    (div_le_one hn).mpr (by linarith [s.property.2])
  change min 1 (max 0 ((1-s.val)*((j:ℝ)/n)+s.val*(((j:ℝ)+1)/n))) = _
  rw [show (1-s.val)*((j:ℝ)/n)+s.val*(((j:ℝ)+1)/n) =
    ((j:ℝ)+s.val)/n by ring, max_eq_right h0, min_eq_right h1]

def scalarSegment (n : ℕ) (j : Fin n) (f : C(Time, ℝ)) : C(Time, ℝ) :=
  ⟨fun s => f (gridTime n j s) - f (gridTime n j zeroTime), by
    unfold gridTime intervalTime clampTime
    fun_prop⟩

@[fun_prop] theorem scalarSegment_continuous (n : ℕ) (j : Fin n) :
    Continuous (scalarSegment n j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Time, ℝ) × Time =>
    p.1 (gridTime n j p.2) - p.1 (gridTime n j zeroTime))
  unfold gridTime intervalTime clampTime
  fun_prop

theorem grid_gaussian (n : ℕ) :
    IsGaussianProcess (fun p : (_j : Fin n) × (Fin 3 × Time) =>
      fun f : Fin 3 → C(Time, ℝ) => scalarSegment n p.1 (f p.2.1) p.2.2)
      coordinateLaw := by
  constructor
  intro I
  let L : (Fin 3 → C(Time, ℝ)) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      ((ContinuousMap.evalCLM ℝ (gridTime n i.val.1 i.val.2.2)).comp
        (ContinuousLinearMap.proj i.val.2.1)) -
      ((ContinuousMap.evalCLM ℝ (gridTime n i.val.1 zeroTime)).comp
        (ContinuousLinearMap.proj i.val.2.1))
  exact coordinate_gaussian.map L

theorem coordinate_eval_memLp (c : Fin 3) (s : Time) :
    MemLp (fun f : Fin 3 → C(Time, ℝ) => f c s) 2 coordinateLaw :=
  (coordinate_gaussian.map ((ContinuousMap.evalCLM ℝ s).comp
    (ContinuousLinearMap.proj c))).memLp_two

theorem gridTime_le_of_lt {n : ℕ} (j k : Fin n) (hjk : j < k) (s t : Time) :
    (gridTime n j s : ℝ) ≤ gridTime n k t := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  rw [gridTime_val, gridTime_val]
  apply (div_le_div_iff_of_pos_right hn).mpr
  linarith [s.property.2, t.property.1]

theorem grid_covariance_of_lt {n : ℕ} (j k : Fin n) (hjk : j < k)
    (c d : Fin 3) (s t : Time) :
    cov[fun f : Fin 3 → C(Time, ℝ) => scalarSegment n j (f c) s,
      fun f => scalarSegment n k (f d) t; coordinateLaw] = 0 := by
  let : IsProbabilityMeasure coordinateLaw := coordinate_gaussian.isProbabilityMeasure
  change cov[fun f : Fin 3 → C(Time, ℝ) =>
    f c (gridTime n j s) - f c (gridTime n j zeroTime),
    fun f => f d (gridTime n k t) - f d (gridTime n k zeroTime); coordinateLaw] = 0
  rw [covariance_fun_sub_fun_sub (coordinate_eval_memLp _ _) (coordinate_eval_memLp _ _)
    (coordinate_eval_memLp _ _) (coordinate_eval_memLp _ _)]
  simp only [coordinate_covariance]
  by_cases hcd : c = d
  · simp only [ite_eq_left hcd,
      min_eq_left (gridTime_le_of_lt j k hjk s t),
      min_eq_left (gridTime_le_of_lt j k hjk s zeroTime),
      min_eq_left (gridTime_le_of_lt j k hjk zeroTime t),
      min_eq_left (gridTime_le_of_lt j k hjk zeroTime zeroTime)]
    ring
  · simp [hcd]

theorem grid_segment_independence (n : ℕ) :
    iIndepFun (fun j : Fin n => fun f : Fin 3 → C(Time, ℝ) =>
      fun c => scalarSegment n j (f c)) coordinateLaw := by
  have hi := (grid_gaussian n).iIndepFun_of_covariance_eq_zero
    (fun (j : Fin n) (p : Fin 3 × Time) =>
      (by fun_prop : Measurable (fun f : Fin 3 → C(Time, ℝ) =>
      scalarSegment n j (f p.1) p.2)).aemeasurable)
    (fun (j k : Fin n) hjk (s t : Fin 3 × Time) => by
      rcases lt_or_gt_of_ne hjk with h | h
      · exact grid_covariance_of_lt j k h s.1 t.1 s.2 t.2
      · rw [covariance_comm]
        exact grid_covariance_of_lt k j h t.1 s.1 t.2 s.2)
  have hd := hi.comp (fun _ f => fun c : Fin 3 => fun m : ℕ =>
    f (c, TopologicalSpace.denseSeq Time m)) (fun _ => by fun_prop)
  have hh := hd.comp (fun _ f => fun c =>
    OAI.HardSphere.Wiener.denseEval_embedding.invFun (f c))
    (fun _ => Measurable.of_eval fun c =>
      OAI.HardSphere.Wiener.denseEval_embedding.measurable_invFun.comp
        (measurable_pi_apply c))
  convert hh using 1
  funext j f c
  exact (OAI.HardSphere.Wiener.denseEval_embedding.leftInverse_invFun
    (scalarSegment n j (f c))).symm

end SFLean.Full.W.AFC03
