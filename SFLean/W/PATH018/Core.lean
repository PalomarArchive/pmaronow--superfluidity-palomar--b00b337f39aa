module

public import SFLean.Full.Defs.Paths.SplitNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import OAI.Analysis.HardSphere.Bridges.BridgeSplit

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH018

open SFLean.Full.Defs.Paths

abbrev BridgeFamily (N : ℕ) := Direction N → C(Time, ℝ)

def familyLaw (N : ℕ) : Measure (BridgeFamily N) :=
  Measure.pi (fun _ => bridgeLaw)

theorem family_probability (N : ℕ) : IsProbabilityMeasure (familyLaw N) := by
  let : IsProbabilityMeasure bridgeLaw := by
    rw [OAIBridge.bridge_correspondence.2]
    infer_instance
  unfold familyLaw
  infer_instance

def physicalPaths (N : ℕ) (β : Duration) (X Y : Start N)
    (b : BridgeFamily N) : ContainerPath N :=
  ⟨fun t i => WithLp.toLp 2 (fun c =>
    X i c + t.val * (Y i c - X i c) + Real.sqrt (2 * β.val) * b (i,c) t),
    by fun_prop⟩

theorem continuous_physicalPaths (N : ℕ) (β : Duration) :
    Continuous (fun p : (Start N × Start N) × BridgeFamily N =>
      physicalPaths N β p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ((Start N × Start N) × BridgeFamily N) × Time =>
    fun i => WithLp.toLp 2 (fun c => p.1.1.1 i c +
      p.2.val * (p.1.1.2 i c - p.1.1.1 i c) +
      Real.sqrt (2 * β.val) * p.1.2 (i,c) p.2))
  fun_prop

theorem normalizedBridge_eq (N : ℕ) (β : Duration) (X Y : Start N) :
    normalizedEuclideanBridge N β X Y =
      (familyLaw N).map (physicalPaths N β X Y) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let F : (Direction N → Noise) → BridgeFamily N := fun ω d => bridge (ω d)
  have hm : Measurable F := Measurable.of_eval fun d =>
    measurable_bridge.comp (measurable_pi_apply d)
  have hf : (independentNoise N).map F = familyLaw N := by
    unfold independentNoise F familyLaw bridgeLaw
    exact Measure.pi_map_pi (fun _ => measurable_bridge.aemeasurable)
  have hp : Measurable (physicalPaths N β X Y) :=
    ((continuous_physicalPaths N β).comp
      ((continuous_const (y := (X, Y))).prodMk continuous_id)).measurable
  rw [← hf, Measure.map_map hp hm]
  rfl

theorem continuous_splitEuclidean (N : ℕ) (β γ : Duration) :
    Continuous (splitEuclidean N β γ) := by
  have hp : Continuous (prefixTime β γ) := by unfold prefixTime; fun_prop
  have hs : Continuous (suffixTime β γ) := by unfold suffixTime; fun_prop
  refine ((continuous_eval_const _).prodMk ?_)
  exact (ContinuousMap.continuous_precomp
    (show C(Time, Time) from ⟨prefixTime β γ, hp⟩)).prodMk
      (ContinuousMap.continuous_precomp
        (show C(Time, Time) from ⟨suffixTime β γ, hs⟩))

def cutTime (β γ : Duration) : Time := prefixTime β γ oneTime

theorem cutTime_val (β γ : Duration) :
    (cutTime β γ).val = β.val / (β.val + γ.val) := by
  simp [cutTime, prefixTime, oneTime]

theorem prefixTime_eq (β γ : Duration) (t : Time) :
    prefixTime β γ t = OAI.HardSphere.Wiener.prefixTime (cutTime β γ) t := by
  apply Subtype.ext
  simp [prefixTime, OAI.HardSphere.Wiener.prefixTime, cutTime_val]

theorem suffixTime_eq (β γ : Duration) (t : Time) :
    suffixTime β γ t = OAI.HardSphere.Wiener.suffixTime (cutTime β γ) t := by
  apply Subtype.ext
  change (β.val + γ.val * t.val) / (β.val + γ.val) =
    (cutTime β γ).val + (1 - (cutTime β γ).val) * t.val
  rw [cutTime_val]
  field_simp [(add_pos β.property γ.property).ne']
  <;> ring

def cutMean (N : ℕ) (β γ : Duration) (X Z : Start N) : Start N :=
  fun i => X i + (cutTime β γ).val • (Z i - X i)

def cutPosition (N : ℕ) (β γ : Duration) (X Z : Start N)
    (z : Direction N → ℝ) : Start N :=
  fun i => cutMean N β γ X Z i +
    Real.sqrt (2 * (β.val + γ.val)) • WithLp.toLp 2 (fun c => z (i,c))

theorem sqrt_prefix (β γ : Duration) :
    Real.sqrt (2 * (β.val + γ.val)) * Real.sqrt (cutTime β γ).val =
      Real.sqrt (2 * β.val) := by
  rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (add_pos β.property γ.property).le),
    cutTime_val]
  congr 1
  field_simp [(add_pos β.property γ.property).ne']

theorem sqrt_suffix (β γ : Duration) :
    Real.sqrt (2 * (β.val + γ.val)) * Real.sqrt (1 - (cutTime β γ).val) =
      Real.sqrt (2 * γ.val) := by
  rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (add_pos β.property γ.property).le),
    cutTime_val]
  congr 1
  field_simp [(add_pos β.property γ.property).ne']
  <;> ring

def cutGaussian (N : ℕ) (u : Time) : Measure (Direction N → ℝ) :=
  Measure.pi (fun _ => ProbabilityTheory.gaussianReal 0
    (Real.toNNReal (u.val - u.val ^ 2)))

theorem cutGaussian_probability (N : ℕ) (u : Time) :
    IsProbabilityMeasure (cutGaussian N u) := by
  unfold cutGaussian
  infer_instance

def familyScale (N : ℕ) (a : ℝ) (b : BridgeFamily N) : BridgeFamily N :=
  fun d => a • b d

theorem continuous_familyScale (N : ℕ) (a : ℝ) : Continuous (familyScale N a) := by
  unfold familyScale
  fun_prop

def familyTriple (N : ℕ) (u : Time) (b : BridgeFamily N) :
    ((Direction N → ℝ) × BridgeFamily N) × BridgeFamily N :=
  ((fun d => b d u, fun d => OAI.HardSphere.Wiener.bridgePrefix u (b d)),
    fun d => OAI.HardSphere.Wiener.bridgeRemainder u (b d))

theorem continuous_familyTriple (N : ℕ) (u : Time) :
    Continuous (familyTriple N u) := by
  unfold familyTriple
  fun_prop

theorem familyTriple_law (N : ℕ) (u : Time) :
    (familyLaw N).map (familyTriple N u) =
      ((cutGaussian N u).prod
        ((familyLaw N).map (familyScale N (Real.sqrt u.val)))).prod
          ((familyLaw N).map (familyScale N (Real.sqrt (1 - u.val)))) := by
  let : IsProbabilityMeasure bridgeLaw := by
    rw [OAIBridge.bridge_correspondence.2]
    infer_instance
  let g := ProbabilityTheory.gaussianReal 0 (Real.toNNReal (u.val - u.val ^ 2))
  let l := bridgeLaw.map (fun b : C(Time, ℝ) => Real.sqrt u.val • b)
  let r := bridgeLaw.map (fun b : C(Time, ℝ) => Real.sqrt (1 - u.val) • b)
  let T (b : C(Time, ℝ)) :=
    ((b u, OAI.HardSphere.Wiener.bridgePrefix u b),
      OAI.HardSphere.Wiener.bridgeRemainder u b)
  have hT : Measurable T := by unfold T; fun_prop
  have hscalar : bridgeLaw.map T = (g.prod l).prod r := by
    dsimp [g, l, r, T]
    rw [OAIBridge.bridge_correspondence.2]
    exact OAI.HardSphere.Wiener.bridge_three_law u
  have hcoords : (familyLaw N).map (fun b d => T (b d)) =
      Measure.pi (fun _ : Direction N => (g.prod l).prod r) := by
    unfold familyLaw
    rw [Measure.pi_map_pi (fun _ => hT.aemeasurable)]
    simp only [hscalar]
  have h₁ := measurePreserving_arrowProdEquivProdArrow ℝ C(Time, ℝ) (Direction N)
    (fun _ => g) (fun _ => l)
  have h₂ := measurePreserving_arrowProdEquivProdArrow (ℝ × C(Time, ℝ)) C(Time, ℝ)
    (Direction N) (fun _ => g.prod l) (fun _ => r)
  have ht := (h₁.prod (MeasurePreserving.id (Measure.pi (fun _ : Direction N => r)))).comp h₂
  have hl : (familyLaw N).map (familyScale N (Real.sqrt u.val)) =
      Measure.pi (fun _ : Direction N => l) := by
    unfold familyLaw familyScale l
    exact Measure.pi_map_pi (fun _ => (by fun_prop :
      Measurable (fun b : C(Time, ℝ) => Real.sqrt u.val • b)).aemeasurable)
  have hr : (familyLaw N).map (familyScale N (Real.sqrt (1 - u.val))) =
      Measure.pi (fun _ : Direction N => r) := by
    unfold familyLaw familyScale r
    exact Measure.pi_map_pi (fun _ => (by fun_prop :
      Measurable (fun b : C(Time, ℝ) => Real.sqrt (1 - u.val) • b)).aemeasurable)
  rw [hl, hr]
  change _ = ((Measure.pi (fun _ : Direction N => g)).prod
    (Measure.pi (fun _ : Direction N => l))).prod (Measure.pi (fun _ : Direction N => r))
  rw [← ht.map_eq, ← hcoords,
    Measure.map_map (f := fun (b : BridgeFamily N) (d : Direction N) => T (b d)) ht.measurable
    (Measurable.of_eval fun d => hT.comp (measurable_pi_apply d))]
  rfl

def scaleTriple (N : ℕ) (u : Time)
    (p : ((Direction N → ℝ) × BridgeFamily N) × BridgeFamily N) :
    ((Direction N → ℝ) × BridgeFamily N) × BridgeFamily N :=
  ((p.1.1, familyScale N (Real.sqrt u.val) p.1.2),
    familyScale N (Real.sqrt (1 - u.val)) p.2)

theorem scaleTriple_law (N : ℕ) (u : Time) :
    (((cutGaussian N u).prod (familyLaw N)).prod (familyLaw N)).map (scaleTriple N u) =
      (familyLaw N).map (familyTriple N u) := by
  let : IsProbabilityMeasure (cutGaussian N u) := cutGaussian_probability N u
  let : IsProbabilityMeasure (familyLaw N) := family_probability N
  rw [familyTriple_law]
  have hl : MeasurePreserving (familyScale N (Real.sqrt u.val)) (familyLaw N)
      ((familyLaw N).map (familyScale N (Real.sqrt u.val))) :=
    ⟨(continuous_familyScale N _).measurable, rfl⟩
  have hr : MeasurePreserving (familyScale N (Real.sqrt (1 - u.val))) (familyLaw N)
      ((familyLaw N).map (familyScale N (Real.sqrt (1 - u.val)))) :=
    ⟨(continuous_familyScale N _).measurable, rfl⟩
  exact (((MeasurePreserving.id (cutGaussian N u)).prod hl).prod hr).map_eq

def splitFromTriple (N : ℕ) (β γ : Duration) (X Z : Start N)
    (p : ((Direction N → ℝ) × BridgeFamily N) × BridgeFamily N) : SplitSpace N :=
  let Y := cutPosition N β γ X Z p.1.1
  (Y, physicalPaths N (addDuration β γ) X Y p.1.2,
    physicalPaths N (addDuration β γ) Y Z p.2)

def splitFromIndependent (N : ℕ) (β γ : Duration) (X Z : Start N)
    (p : ((Direction N → ℝ) × BridgeFamily N) × BridgeFamily N) : SplitSpace N :=
  let Y := cutPosition N β γ X Z p.1.1
  (Y, physicalPaths N β X Y p.1.2, physicalPaths N γ Y Z p.2)

theorem continuous_cutPosition (N : ℕ) (β γ : Duration) (X Z : Start N) :
    Continuous (cutPosition N β γ X Z) := by
  unfold cutPosition
  fun_prop

theorem continuous_splitFromTriple (N : ℕ) (β γ : Duration) (X Z : Start N) :
    Continuous (splitFromTriple N β γ X Z) := by
  have hY : Continuous (fun p : ((Direction N → ℝ) × BridgeFamily N) × BridgeFamily N =>
      cutPosition N β γ X Z p.1.1) :=
    (continuous_cutPosition N β γ X Z).comp (continuous_fst.comp continuous_fst)
  unfold splitFromTriple
  exact hY.prodMk
    (((continuous_physicalPaths N (addDuration β γ)).comp
      ((continuous_const.prodMk hY).prodMk (continuous_snd.comp continuous_fst))).prodMk
    ((continuous_physicalPaths N (addDuration β γ)).comp
      ((hY.prodMk continuous_const).prodMk continuous_snd)))

theorem splitFromTriple_familyTriple (N : ℕ) (β γ : Duration) (X Z : Start N)
    (b : BridgeFamily N) :
    splitFromTriple N β γ X Z (familyTriple N (cutTime β γ) b) =
      splitEuclidean N β γ (physicalPaths N (addDuration β γ) X Z b) := by
  apply Prod.ext
  · ext i c
    change X i c + (cutTime β γ).val * (Z i c - X i c) +
      Real.sqrt (2 * (β.val + γ.val)) * b (i,c) (cutTime β γ) = _
    rfl
  apply Prod.ext
  · ext t i c
    change X i c + t.val *
      (X i c + (cutTime β γ).val * (Z i c - X i c) +
        Real.sqrt (2 * (β.val + γ.val)) * b (i,c) (cutTime β γ) - X i c) +
      Real.sqrt (2 * (β.val + γ.val)) *
        (OAI.HardSphere.Wiener.bridgePrefix (cutTime β γ) (b (i,c)) t) = _
    rw [OAI.HardSphere.Wiener.bridgePrefix_apply, ← prefixTime_eq]
    change _ = X i c + (prefixTime β γ t).val * (Z i c - X i c) +
      Real.sqrt (2 * (β.val + γ.val)) * b (i,c) (prefixTime β γ t)
    simp only [prefixTime, cutTime_val]
    ring
  · ext t i c
    change (X i c + (cutTime β γ).val * (Z i c - X i c) +
        Real.sqrt (2 * (β.val + γ.val)) * b (i,c) (cutTime β γ)) +
      t.val * (Z i c - (X i c + (cutTime β γ).val * (Z i c - X i c) +
        Real.sqrt (2 * (β.val + γ.val)) * b (i,c) (cutTime β γ))) +
      Real.sqrt (2 * (β.val + γ.val)) *
        OAI.HardSphere.Wiener.bridgeRemainder (cutTime β γ) (b (i,c)) t = _
    rw [OAI.HardSphere.Wiener.bridgeRemainder_apply, ← suffixTime_eq]
    change _ = X i c + (suffixTime β γ t).val * (Z i c - X i c) +
      Real.sqrt (2 * (β.val + γ.val)) * b (i,c) (suffixTime β γ t)
    have hs : (suffixTime β γ t).val =
        (cutTime β γ).val + (1 - (cutTime β γ).val) * t.val := by
      rw [suffixTime_eq]
      rfl
    rw [hs]
    ring

theorem splitFromTriple_scaleTriple (N : ℕ) (β γ : Duration) (X Z : Start N)
    (p : ((Direction N → ℝ) × BridgeFamily N) × BridgeFamily N) :
    splitFromTriple N β γ X Z (scaleTriple N (cutTime β γ) p) =
      splitFromIndependent N β γ X Z p := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · ext t i c
    change _ + Real.sqrt (2 * (β.val + γ.val)) *
      (Real.sqrt (cutTime β γ).val * p.1.2 (i,c) t) =
        _ + Real.sqrt (2 * β.val) * p.1.2 (i,c) t
    rw [← mul_assoc, sqrt_prefix]
    rfl
  · ext t i c
    change _ + Real.sqrt (2 * (β.val + γ.val)) *
      (Real.sqrt (1 - (cutTime β γ).val) * p.2 (i,c) t) =
        _ + Real.sqrt (2 * γ.val) * p.2 (i,c) t
    rw [← mul_assoc, sqrt_suffix]
    rfl

theorem normalized_split_law (N : ℕ) (β γ : Duration) (X Z : Start N) :
    (normalizedEuclideanBridge N (addDuration β γ) X Z).map (splitEuclidean N β γ) =
      (((cutGaussian N (cutTime β γ)).prod (familyLaw N)).prod (familyLaw N)).map
        (splitFromIndependent N β γ X Z) := by
  have h := congrArg (fun μ => μ.map (splitFromTriple N β γ X Z))
    (scaleTriple_law N (cutTime β γ))
  have hscale : Measurable (scaleTriple N (cutTime β γ)) := by
    unfold scaleTriple
    exact ((measurable_fst.comp measurable_fst).prodMk
      ((continuous_familyScale N _).measurable.comp
        (measurable_snd.comp measurable_fst))).prodMk
      ((continuous_familyScale N _).measurable.comp measurable_snd)
  rw [Measure.map_map (continuous_splitFromTriple N β γ X Z).measurable hscale,
    Measure.map_map (continuous_splitFromTriple N β γ X Z).measurable
      (continuous_familyTriple N (cutTime β γ)).measurable] at h
  simp only [Function.comp_def, splitFromTriple_scaleTriple,
    splitFromTriple_familyTriple] at h
  rw [normalizedBridge_eq, Measure.map_map
    (f := physicalPaths N (addDuration β γ) X Z)
    (continuous_splitEuclidean N β γ).measurable
    ((continuous_physicalPaths N (addDuration β γ)).comp
      ((continuous_const (y := (X,Z))).prodMk continuous_id)).measurable]
  exact h.symm

end SFLean.Full.W.PATH018
