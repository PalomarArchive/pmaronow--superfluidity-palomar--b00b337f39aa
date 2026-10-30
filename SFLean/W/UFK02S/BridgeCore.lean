module

public import SFLean.W.PATH018.Core
public import SFLean.W.HFKA.BridgeWeights

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK02S

open SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.BHYP
open SFLean.Full.W.PATH018 (cutTime cutTime_val prefixTime_eq suffixTime_eq sqrt_prefix sqrt_suffix)

set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev BridgeFamily (ι : Type) [Fintype ι] [DecidableEq ι] := ι → C(Time, ℝ)

def familyLaw (ι : Type) [Fintype ι] [DecidableEq ι] : Measure (BridgeFamily ι) :=
  Measure.pi (fun _ => bridgeLaw)

theorem family_probability (ι : Type) [Fintype ι] [DecidableEq ι] : IsProbabilityMeasure (familyLaw ι) := by
  let : IsProbabilityMeasure bridgeLaw := by
    rw [OAIBridge.bridge_correspondence.2]
    infer_instance
  unfold familyLaw
  infer_instance

def physicalPaths (ι : Type) [Fintype ι] [DecidableEq ι] (β : Duration) (X Y : Euclidean ι)
    (b : BridgeFamily ι) : C(Time, Euclidean ι) :=
  ⟨fun t => WithLp.toLp 2 (fun i =>
    X i + t.val * (Y i - X i) + Real.sqrt (2 * β.val) * b i t),
    by fun_prop⟩

theorem continuous_physicalPaths (ι : Type) [Fintype ι] [DecidableEq ι] (β : Duration) :
    Continuous (fun p : (Euclidean ι × Euclidean ι) × BridgeFamily ι =>
      physicalPaths ι β p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ((Euclidean ι × Euclidean ι) × BridgeFamily ι) × Time =>
    WithLp.toLp 2 (fun i => p.1.1.1 i +
      p.2.val * (p.1.1.2 i - p.1.1.1 i) +
      Real.sqrt (2 * β.val) * p.1.2 i p.2))
  fun_prop

abbrev SplitSpace (ι : Type) := Euclidean ι × (C(Time, Euclidean ι) × C(Time, Euclidean ι))

def normalizedBridge (ι : Type) [Fintype ι] [DecidableEq ι]
    (β : Duration) (X Y : Euclidean ι) : Measure C(Time, Euclidean ι) :=
  (familyLaw ι).map (physicalPaths ι β X Y)

def splitEuclidean (ι : Type) [Fintype ι] [DecidableEq ι]
    (β γ : Duration) (x : C(Time, Euclidean ι)) : SplitSpace ι :=
  (x (cutTime β γ),
    ⟨fun s => x (prefixTime β γ s), by unfold prefixTime; fun_prop⟩,
    ⟨fun s => x (suffixTime β γ s), by unfold suffixTime; fun_prop⟩)

theorem continuous_splitEuclidean (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) :
    Continuous (splitEuclidean ι β γ) := by
  have hp : Continuous (prefixTime β γ) := by unfold prefixTime; fun_prop
  have hs : Continuous (suffixTime β γ) := by unfold suffixTime; fun_prop
  refine ((continuous_eval_const _).prodMk ?_)
  exact (ContinuousMap.continuous_precomp
    (show C(Time, Time) from ⟨prefixTime β γ, hp⟩)).prodMk
      (ContinuousMap.continuous_precomp
        (show C(Time, Time) from ⟨suffixTime β γ, hs⟩))

def cutMean (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι) : Euclidean ι :=
  X + (cutTime β γ).val • (Z - X)

def cutPosition (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι)
    (z : ι → ℝ) : Euclidean ι :=
  cutMean ι β γ X Z +
    Real.sqrt (2 * (β.val + γ.val)) • WithLp.toLp 2 z

def cutGaussian (ι : Type) [Fintype ι] [DecidableEq ι] (u : Time) : Measure (ι → ℝ) :=
  Measure.pi (fun _ => ProbabilityTheory.gaussianReal 0
    (Real.toNNReal (u.val - u.val ^ 2)))

theorem cutGaussian_probability (ι : Type) [Fintype ι] [DecidableEq ι] (u : Time) :
    IsProbabilityMeasure (cutGaussian ι u) := by
  unfold cutGaussian
  infer_instance

def familyScale (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℝ) (b : BridgeFamily ι) : BridgeFamily ι :=
  fun d => a • b d

theorem continuous_familyScale (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℝ) : Continuous (familyScale ι a) := by
  unfold familyScale
  fun_prop

def familyTriple (ι : Type) [Fintype ι] [DecidableEq ι] (u : Time) (b : BridgeFamily ι) :
    ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι :=
  ((fun d => b d u, fun d => OAI.HardSphere.Wiener.bridgePrefix u (b d)),
    fun d => OAI.HardSphere.Wiener.bridgeRemainder u (b d))

theorem continuous_familyTriple (ι : Type) [Fintype ι] [DecidableEq ι] (u : Time) :
    Continuous (familyTriple ι u) := by
  unfold familyTriple
  fun_prop

theorem familyTriple_law (ι : Type) [Fintype ι] [DecidableEq ι] (u : Time) :
    (familyLaw ι).map (familyTriple ι u) =
      ((cutGaussian ι u).prod
        ((familyLaw ι).map (familyScale ι (Real.sqrt u.val)))).prod
          ((familyLaw ι).map (familyScale ι (Real.sqrt (1 - u.val)))) := by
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
  have hcoords : (familyLaw ι).map (fun b d => T (b d)) =
      Measure.pi (fun _ : ι => (g.prod l).prod r) := by
    unfold familyLaw
    rw [Measure.pi_map_pi (fun _ => hT.aemeasurable)]
    simp only [hscalar]
  have h₁ := measurePreserving_arrowProdEquivProdArrow ℝ C(Time, ℝ) (ι)
    (fun _ => g) (fun _ => l)
  have h₂ := measurePreserving_arrowProdEquivProdArrow (ℝ × C(Time, ℝ)) C(Time, ℝ)
    (ι) (fun _ => g.prod l) (fun _ => r)
  have ht := (h₁.prod (MeasurePreserving.id (Measure.pi (fun _ : ι => r)))).comp h₂
  have hl : (familyLaw ι).map (familyScale ι (Real.sqrt u.val)) =
      Measure.pi (fun _ : ι => l) := by
    unfold familyLaw familyScale l
    exact Measure.pi_map_pi (fun _ => (by fun_prop :
      Measurable (fun b : C(Time, ℝ) => Real.sqrt u.val • b)).aemeasurable)
  have hr : (familyLaw ι).map (familyScale ι (Real.sqrt (1 - u.val))) =
      Measure.pi (fun _ : ι => r) := by
    unfold familyLaw familyScale r
    exact Measure.pi_map_pi (fun _ => (by fun_prop :
      Measurable (fun b : C(Time, ℝ) => Real.sqrt (1 - u.val) • b)).aemeasurable)
  rw [hl, hr]
  change _ = ((Measure.pi (fun _ : ι => g)).prod
    (Measure.pi (fun _ : ι => l))).prod (Measure.pi (fun _ : ι => r))
  rw [← ht.map_eq, ← hcoords,
    Measure.map_map (f := fun (b : BridgeFamily ι) (d : ι) => T (b d)) ht.measurable
    (Measurable.of_eval fun d => hT.comp (measurable_pi_apply d))]
  rfl

def scaleTriple (ι : Type) [Fintype ι] [DecidableEq ι] (u : Time)
    (p : ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι) :
    ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι :=
  ((p.1.1, familyScale ι (Real.sqrt u.val) p.1.2),
    familyScale ι (Real.sqrt (1 - u.val)) p.2)

theorem scaleTriple_law (ι : Type) [Fintype ι] [DecidableEq ι] (u : Time) :
    (((cutGaussian ι u).prod (familyLaw ι)).prod (familyLaw ι)).map (scaleTriple ι u) =
      (familyLaw ι).map (familyTriple ι u) := by
  let : IsProbabilityMeasure (cutGaussian ι u) := cutGaussian_probability ι u
  let : IsProbabilityMeasure (familyLaw ι) := family_probability ι
  rw [familyTriple_law]
  have hl : MeasurePreserving (familyScale ι (Real.sqrt u.val)) (familyLaw ι)
      ((familyLaw ι).map (familyScale ι (Real.sqrt u.val))) :=
    ⟨(continuous_familyScale ι _).measurable, rfl⟩
  have hr : MeasurePreserving (familyScale ι (Real.sqrt (1 - u.val))) (familyLaw ι)
      ((familyLaw ι).map (familyScale ι (Real.sqrt (1 - u.val)))) :=
    ⟨(continuous_familyScale ι _).measurable, rfl⟩
  exact (((MeasurePreserving.id (cutGaussian ι u)).prod hl).prod hr).map_eq

def splitFromTriple (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι)
    (p : ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι) : SplitSpace ι :=
  let Y := cutPosition ι β γ X Z p.1.1
  (Y, physicalPaths ι (addDuration β γ) X Y p.1.2,
    physicalPaths ι (addDuration β γ) Y Z p.2)

def splitFromIndependent (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι)
    (p : ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι) : SplitSpace ι :=
  let Y := cutPosition ι β γ X Z p.1.1
  (Y, physicalPaths ι β X Y p.1.2, physicalPaths ι γ Y Z p.2)

theorem continuous_cutPosition (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι) :
    Continuous (cutPosition ι β γ X Z) := by
  unfold cutPosition
  fun_prop

theorem continuous_splitFromTriple (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι) :
    Continuous (splitFromTriple ι β γ X Z) := by
  have hY : Continuous (fun p : ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι =>
      cutPosition ι β γ X Z p.1.1) :=
    (continuous_cutPosition ι β γ X Z).comp (continuous_fst.comp continuous_fst)
  unfold splitFromTriple
  exact hY.prodMk
    (((continuous_physicalPaths ι (addDuration β γ)).comp
      ((continuous_const.prodMk hY).prodMk (continuous_snd.comp continuous_fst))).prodMk
    ((continuous_physicalPaths ι (addDuration β γ)).comp
      ((hY.prodMk continuous_const).prodMk continuous_snd)))

theorem splitFromTriple_familyTriple (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι)
    (b : BridgeFamily ι) :
    splitFromTriple ι β γ X Z (familyTriple ι (cutTime β γ) b) =
      splitEuclidean ι β γ (physicalPaths ι (addDuration β γ) X Z b) := by
  apply Prod.ext
  · ext i
    change X i + (cutTime β γ).val * (Z i - X i) +
      Real.sqrt (2 * (β.val + γ.val)) * b i (cutTime β γ) = _
    rfl
  apply Prod.ext
  · ext t i
    change X i + t.val *
      (X i + (cutTime β γ).val * (Z i - X i) +
        Real.sqrt (2 * (β.val + γ.val)) * b i (cutTime β γ) - X i) +
      Real.sqrt (2 * (β.val + γ.val)) *
        (OAI.HardSphere.Wiener.bridgePrefix (cutTime β γ) (b i) t) = _
    rw [OAI.HardSphere.Wiener.bridgePrefix_apply, ← prefixTime_eq]
    change _ = X i + (prefixTime β γ t).val * (Z i - X i) +
      Real.sqrt (2 * (β.val + γ.val)) * b i (prefixTime β γ t)
    simp only [prefixTime, cutTime_val]
    ring
  · ext t i
    change (X i + (cutTime β γ).val * (Z i - X i) +
        Real.sqrt (2 * (β.val + γ.val)) * b i (cutTime β γ)) +
      t.val * (Z i - (X i + (cutTime β γ).val * (Z i - X i) +
        Real.sqrt (2 * (β.val + γ.val)) * b i (cutTime β γ))) +
      Real.sqrt (2 * (β.val + γ.val)) *
        OAI.HardSphere.Wiener.bridgeRemainder (cutTime β γ) (b i) t = _
    rw [OAI.HardSphere.Wiener.bridgeRemainder_apply, ← suffixTime_eq]
    change _ = X i + (suffixTime β γ t).val * (Z i - X i) +
      Real.sqrt (2 * (β.val + γ.val)) * b i (suffixTime β γ t)
    have hs : (suffixTime β γ t).val =
        (cutTime β γ).val + (1 - (cutTime β γ).val) * t.val := by
      rw [suffixTime_eq]
      rfl
    rw [hs]
    ring

theorem splitFromTriple_scaleTriple (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι)
    (p : ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι) :
    splitFromTriple ι β γ X Z (scaleTriple ι (cutTime β γ) p) =
      splitFromIndependent ι β γ X Z p := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · ext t i
    change _ + Real.sqrt (2 * (β.val + γ.val)) *
      (Real.sqrt (cutTime β γ).val * p.1.2 i t) =
        _ + Real.sqrt (2 * β.val) * p.1.2 i t
    rw [← mul_assoc, sqrt_prefix]
    rfl
  · ext t i
    change _ + Real.sqrt (2 * (β.val + γ.val)) *
      (Real.sqrt (1 - (cutTime β γ).val) * p.2 i t) =
        _ + Real.sqrt (2 * γ.val) * p.2 i t
    rw [← mul_assoc, sqrt_suffix]
    rfl

theorem normalized_split_law (ι : Type) [Fintype ι] [DecidableEq ι] (β γ : Duration) (X Z : Euclidean ι) :
    (normalizedBridge ι (addDuration β γ) X Z).map (splitEuclidean ι β γ) =
      (((cutGaussian ι (cutTime β γ)).prod (familyLaw ι)).prod (familyLaw ι)).map
        (splitFromIndependent ι β γ X Z) := by
  have h := congrArg (fun μ => μ.map (splitFromTriple ι β γ X Z))
    (scaleTriple_law ι (cutTime β γ))
  have hscale : Measurable (scaleTriple ι (cutTime β γ)) := by
    unfold scaleTriple
    exact ((measurable_fst.comp measurable_fst).prodMk
      ((continuous_familyScale ι _).measurable.comp
        (measurable_snd.comp measurable_fst))).prodMk
      ((continuous_familyScale ι _).measurable.comp measurable_snd)
  rw [Measure.map_map (continuous_splitFromTriple ι β γ X Z).measurable hscale,
    Measure.map_map (continuous_splitFromTriple ι β γ X Z).measurable
      (continuous_familyTriple ι (cutTime β γ)).measurable] at h
  simp only [Function.comp_def, splitFromTriple_scaleTriple,
    splitFromTriple_familyTriple] at h
  rw [normalizedBridge, Measure.map_map
    (f := physicalPaths ι (addDuration β γ) X Z)
    (continuous_splitEuclidean ι β γ).measurable
    ((continuous_physicalPaths ι (addDuration β γ)).comp
      ((continuous_const (y := (X,Z))).prodMk continuous_id)).measurable]
  exact h.symm

end SFLean.Full.W.UFK02S
