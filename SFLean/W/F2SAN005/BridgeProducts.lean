module

public import SFLean.Full.Fix2.SAND.Paths
public import SFLean.W.PATH005.Kernel
public import SFLean.W.PATH009.GaussianLattice

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.F2SAN005

open SFLean.Full.Defs.Paths

def splitPaths (N : ℕ) (w : ContainerPath N) (i : Fin N) : ContainerPath 1 :=
  ⟨fun t _ => w t i, by fun_prop⟩

def assemblePaths (N : ℕ) (w : Fin N → ContainerPath 1) : ContainerPath N :=
  ⟨fun t i => w i t 0, by fun_prop⟩

theorem continuous_splitPaths (N : ℕ) : Continuous (splitPaths N) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => fun _ : Fin 1 => p.1 p.2 i)
  fun_prop

theorem continuous_assemblePaths (N : ℕ) : Continuous (assemblePaths N) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Fin N → ContainerPath 1) × Time => fun i => p.1 i p.2 0)
  fun_prop

theorem assemble_splitPaths (N : ℕ) (w : ContainerPath N) :
    assemblePaths N (splitPaths N w) = w := by
  ext t i c
  rfl

theorem split_assemblePaths (N : ℕ) (w : Fin N → ContainerPath 1) :
    splitPaths N (assemblePaths N w) = w := by
  funext i
  ext t j c
  exact congrArg (fun k => w i t k c) (Subsingleton.elim _ _)

def splitNoise (N : ℕ) (ω : Direction N → Noise) (i : Fin N) (d : Direction 1) : Noise :=
  ω (i, d.2)

theorem measurable_splitNoise (N : ℕ) : Measurable (splitNoise N) := by
  unfold splitNoise
  fun_prop

theorem splitNoise_law (N : ℕ) :
    (independentNoise N).map (splitNoise N) =
      Measure.pi (fun _ : Fin N => independentNoise 1) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let e : Direction N ≃ Fin N × Direction 1 :=
    { toFun := fun p => (p.1, 0, p.2)
      invFun := fun p => (p.1, p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun p => by
        rcases p with ⟨i, j, c⟩
        have hj : j = 0 := Subsingleton.elim _ _
        simp [hj] }
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin N × Direction 1 => Noise) e
  let C := MeasurableEquiv.curry (Fin N) (Direction 1) Noise
  have he := Measure.infinitePi_map_piCongrLeft
    (fun _ : Fin N × Direction 1 => noiseLaw) e
  have hc := Measure.infinitePi_map_curry (fun (_ : Fin N) (_ : Direction 1) => noiseLaw)
  have hm : splitNoise N = C ∘ E := by
    funext ω i d
    simp [splitNoise, C, E, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
  rw [hm, ← Measure.map_map C.measurable E.measurable]
  have ht := congrArg (fun μ => μ.map C) he
  rw [hc] at ht
  simpa only [Measure.infinitePi_eq_pi, independentNoise] using ht

theorem split_normalizedEuclideanBridge (N : ℕ) (β : Duration) (X Y : Start N) :
    (normalizedEuclideanBridge N β X Y).map (splitPaths N) =
      Measure.pi (fun i : Fin N =>
        normalizedEuclideanBridge 1 β (fun _ => X i) (fun _ => Y i)) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have : IsProbabilityMeasure (independentNoise 1) := by
    unfold independentNoise
    infer_instance
  have (i : Fin N) : IsProbabilityMeasure
      (normalizedEuclideanBridge 1 β (fun _ => X i) (fun _ => Y i)) :=
    PATH005.normalized_bridge_probability _ _ _ _
  unfold normalizedEuclideanBridge
  rw [Measure.map_map (continuous_splitPaths N).measurable (measurable_euclideanPaths N β X Y)]
  rw [← Measure.pi_map_pi (fun i : Fin N =>
    (measurable_euclideanPaths 1 β (fun _ => X i) (fun _ => Y i)).aemeasurable)]
  rw [← splitNoise_law N, Measure.map_map]
  · rfl
  · exact Measurable.of_eval (fun i =>
      (measurable_euclideanPaths 1 β (fun _ => X i) (fun _ => Y i)).comp (measurable_pi_apply i))
  · exact measurable_splitNoise N

theorem pi_smul_finite {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ⊤) :
    Measure.pi (fun i => c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  let (i : ι) : IsFiniteMeasure (c i • μ i) := (μ i).smul_finite (hc i)
  apply Measure.pi_eq
  intro s _
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib]

theorem euclideanBridge_finite (N : ℕ) (β : Duration) (X Y : Start N) :
    IsFiniteMeasure (euclideanBridge N β X Y) := by
  have := PATH005.normalized_bridge_probability N β X Y
  exact (normalizedEuclideanBridge N β X Y).smul_finite (PATH005.endpoint_weight_ne_top N β X Y)

theorem split_euclideanBridge (N : ℕ) (β : Duration) (X Y : Start N) :
    (euclideanBridge N β X Y).map (splitPaths N) =
      Measure.pi (fun i : Fin N =>
        euclideanBridge 1 β (fun _ => X i) (fun _ => Y i)) := by
  have (i : Fin N) : IsProbabilityMeasure
      (normalizedEuclideanBridge 1 β (fun _ => X i) (fun _ => Y i)) :=
    PATH005.normalized_bridge_probability _ _ _ _
  unfold euclideanBridge
  rw [Measure.map_smul, split_normalizedEuclideanBridge,
    pi_smul_finite _ _ (fun i => PATH005.endpoint_weight_ne_top 1 β (fun _ => X i) (fun _ => Y i))]
  congr 1
  simp [endpointWeight]
  exact (continuous_splitPaths N).measurable.aemeasurable

theorem tsum_fin_prod {K : Type*} (N : ℕ) (f : Fin N → K → ℝ≥0∞) :
    (∑' k : Fin N → K, ∏ i, f i (k i)) = ∏ i, ∑' k, f i k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => K)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

theorem freeBridge_finite (g : SFLean.Full.Thermal.Slab.Geometry) (N : ℕ) (u : ℝ)
    (X Y : Start N) : IsFiniteMeasure (SFLean.Full.Thermal.Slab.freeBridge g N u X Y) := by
  cases g with
  | container U => exact euclideanBridge_finite _ _ _ _
  | torus L =>
    open SFLean.Full.Thermal.Slab in
    obtain ⟨C, _, hb⟩ := PATH009.GaussianLatticeBoundStatement_holds L (duration u)
    have hm : freeBridge (.torus L) N u X Y univ =
        ∏ i, ∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity (duration u)
          (Y i - X i + L.val • integerVector k)) := by
      rw [freeBridge, Measure.sum_apply _ MeasurableSet.univ]
      simp_rw [PATH005.euclidean_bridge_univ]
      unfold endpointWeight liftedEndpoint
      simp_rw [add_sub_right_comm]
      exact tsum_fin_prod N (fun i k => ENNReal.ofReal (heatDensity (duration u)
        (Y i - X i + L.val • integerVector k)))
    refine ⟨hm ▸ ENNReal.prod_lt_top (fun i _ => ?_)⟩
    exact lt_of_le_of_lt (hb (Y i - X i)) ENNReal.ofReal_lt_top

theorem pi_sum_finite {K : Type*} (N : ℕ) {X : Fin N → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, K → Measure (X i))
    [∀ i k, SigmaFinite (μ i k)] [∀ i, SigmaFinite (Measure.sum (μ i))] :
    Measure.pi (fun i => Measure.sum (μ i)) =
      Measure.sum (fun k : Fin N → K => Measure.pi (fun i => μ i (k i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [Measure.pi_pi]
  rw [tsum_fin_prod N (fun i k => μ i k (s i))]
  congr 1
  funext i
  rw [Measure.sum_apply _ (hs i)]

def sectorSingleEquiv (N : ℕ) : Sector N ≃ (Fin N → Sector 1) where
  toFun k i _ := k i
  invFun k i := k i 0
  left_inv _ := rfl
  right_inv k := by
    funext i j
    exact congrArg (k i) (Subsingleton.elim _ _)

theorem split_freeBridge (g : SFLean.Full.Thermal.Slab.Geometry) (N : ℕ) (u : ℝ)
    (X Y : Start N) :
    (SFLean.Full.Thermal.Slab.freeBridge g N u X Y).map (splitPaths N) =
      Measure.pi (fun i : Fin N =>
        SFLean.Full.Thermal.Slab.freeBridge g 1 u (fun _ => X i) (fun _ => Y i)) := by
  cases g with
  | container U => exact split_euclideanBridge _ _ _ _
  | torus L =>
    open SFLean.Full.Thermal.Slab in
    have (i : Fin N) : IsFiniteMeasure
        (Measure.sum (fun k : Sector 1 => euclideanBridge 1 (duration u) (fun _ => X i)
          (liftedEndpoint 1 L (fun _ => Y i) k))) :=
      freeBridge_finite (.torus L) 1 u (fun _ => X i) (fun _ => Y i)
    have (i : Fin N) (k : Sector 1) : IsFiniteMeasure
        (euclideanBridge 1 (duration u) (fun _ => X i)
          (liftedEndpoint 1 L (fun _ => Y i) k)) :=
      euclideanBridge_finite _ _ _ _
    rw [freeBridge, Measure.map_sum (continuous_splitPaths N).measurable.aemeasurable]
    simp_rw [split_euclideanBridge]
    change _ = Measure.pi (fun i : Fin N => Measure.sum (fun k : Sector 1 =>
      euclideanBridge 1 (duration u) (fun _ => X i) (liftedEndpoint 1 L (fun _ => Y i) k)))
    rw [pi_sum_finite]
    rw [← Measure.sum_comp_equiv (sectorSingleEquiv N).symm]
    congr 1
    funext k
    change Measure.pi _ = Measure.pi _
    apply congrArg Measure.pi
    funext i
    apply congrArg (euclideanBridge 1 (duration u) (fun _ => X i))
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

end SFLean.Full.W.F2SAN005
