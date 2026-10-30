module

public import SFLean.Full.Cycles.ProductNodes
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-! Euclidean bridge factorization by a split of the particle labels. -/

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CYW009

open SFLean.Full.Defs.Paths SFLean.Full.Cycles

def splitDirections {N m r : ℕ} (e : SplitLabels N m r) :
    Direction N ≃ (Direction m ⊕ Direction r) :=
  (e.prodCongr (Equiv.refl (Fin 3))).trans
    (Equiv.sumProdDistrib (Fin m) (Fin r) (Fin 3))

def splitNoise {N m r : ℕ} (e : SplitLabels N m r) (ω : Direction N → Noise) :
    (Direction m → Noise) × (Direction r → Noise) :=
  (fun d => ω (e.symm (.inl d.1), d.2),
   fun d => ω (e.symm (.inr d.1), d.2))

theorem splitNoise_preserving {N m r : ℕ} (e : SplitLabels N m r) :
    MeasurePreserving (splitNoise e) (independentNoise N)
      ((independentNoise m).prod (independentNoise r)) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have h := (measurePreserving_sumPiEquivProdPi
    (fun _ : Direction m ⊕ Direction r => noiseLaw)).comp
    (measurePreserving_piCongrLeft
      (fun _ : Direction m ⊕ Direction r => noiseLaw) (splitDirections e))
  convert h using 1 <;> try rfl
  funext ω
  apply Prod.ext <;> funext d
  all_goals
    simp [splitNoise, splitDirections, MeasurableEquiv.coe_sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast]

theorem continuous_splitEuclideanPath {N m r : ℕ} (e : SplitLabels N m r) :
    Continuous (splitEuclideanPath e) := by
  apply Continuous.prodMk
  all_goals
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath N × Time =>
      fun i => p.1 p.2 (e.symm _))
    fun_prop

theorem split_euclideanPaths {N m r : ℕ} (e : SplitLabels N m r)
    (β : Duration) (X Y : Start N) (ω : Direction N → Noise) :
    splitEuclideanPath e (euclideanPaths N β X Y ω) =
      (euclideanPaths m β (splitStart e X).1 (splitStart e Y).1 (splitNoise e ω).1,
       euclideanPaths r β (splitStart e X).2 (splitStart e Y).2 (splitNoise e ω).2) := by
  rfl

theorem independentNoise_probability (N : ℕ) : IsProbabilityMeasure (independentNoise N) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  unfold independentNoise
  infer_instance

theorem normalizedEuclideanBridge_probability (N : ℕ) (β : Duration) (X Y : Start N) :
    IsProbabilityMeasure (normalizedEuclideanBridge N β X Y) := by
  let := independentNoise_probability N
  unfold normalizedEuclideanBridge
  infer_instance

theorem normalizedEuclideanBridge_split {N m r : ℕ} (e : SplitLabels N m r)
    (β : Duration) (X Y : Start N) :
    (normalizedEuclideanBridge N β X Y).map (splitEuclideanPath e) =
      (normalizedEuclideanBridge m β (splitStart e X).1 (splitStart e Y).1).prod
        (normalizedEuclideanBridge r β (splitStart e X).2 (splitStart e Y).2) := by
  let := independentNoise_probability m
  let := independentNoise_probability r
  have hm := measurable_euclideanPaths m β (splitStart e X).1 (splitStart e Y).1
  have hr := measurable_euclideanPaths r β (splitStart e X).2 (splitStart e Y).2
  have hs := splitNoise_preserving e
  unfold normalizedEuclideanBridge
  rw [Measure.map_map (continuous_splitEuclideanPath e).measurable
    (measurable_euclideanPaths N β X Y), Measure.map_prod_map _ _ hm hr,
    ← hs.map_eq, Measure.map_map (hm.prodMap hr) hs.measurable]
  exact congrArg (fun f => (independentNoise N).map f)
    (funext (split_euclideanPaths e β X Y))

theorem endpointWeight_split {N m r : ℕ} (e : SplitLabels N m r)
    (β : Duration) (X Y : Start N) :
    endpointWeight N β X Y =
      endpointWeight m β (splitStart e X).1 (splitStart e Y).1 *
        endpointWeight r β (splitStart e X).2 (splitStart e Y).2 := by
  unfold endpointWeight splitStart
  rw [← e.symm.prod_comp (fun i => ENNReal.ofReal (heatDensity β (Y i - X i))),
    Fintype.prod_sum_type]

theorem EuclideanProductSplitStatement_holds :
    SFLean.Full.Cycles.EuclideanProductSplitStatement := by
  intro N m r e β X Y
  let := normalizedEuclideanBridge_probability r β (splitStart e X).2 (splitStart e Y).2
  unfold euclideanBridge
  rw [Measure.map_smul _ (continuous_splitEuclideanPath e).measurable.aemeasurable,
    normalizedEuclideanBridge_split,
    endpointWeight_split, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

end SFLean.Full.W.CYW009
