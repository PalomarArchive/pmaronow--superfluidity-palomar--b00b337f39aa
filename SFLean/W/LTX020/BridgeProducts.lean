module

public import SFLean.Full.Torus.Vocabulary
public import SFLean.W.SLW042.PhysicalBridges

@[expose] public section

/-! Row product decomposition of the Gaussian and torus bridges. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX020

open SFLean.Full.Defs.Paths

def noiseIndex (N : ℕ) : (Fin N × Direction 1) ≃ Direction N where
  toFun d := (d.1, d.2.2)
  invFun d := (d.1, (0, d.2))
  left_inv d := by
    obtain ⟨i, j, c⟩ := d
    have hj : j = 0 := Subsingleton.elim _ _
    cases hj
    rfl
  right_inv _ := rfl

def flattenNoise (N : ℕ) (ω : Fin N → Direction 1 → Noise) : Direction N → Noise :=
  fun d => ω d.1 (0, d.2)

theorem flattenNoise_preserving (N : ℕ) :
    MeasurePreserving (flattenNoise N)
      (Measure.pi fun _ : Fin N => independentNoise 1) (independentNoise N) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let c := (MeasurableEquiv.curry (Fin N) (Direction 1) Noise).symm
  have hc : MeasurePreserving c
      (Measure.pi fun _ : Fin N => independentNoise 1)
      (Measure.pi fun _ : Fin N × Direction 1 => noiseLaw) := by
    refine ⟨c.measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi, independentNoise] using
      Measure.infinitePi_map_curry_symm
        (fun _ : Fin N => fun _ : Direction 1 => noiseLaw)
  have he := measurePreserving_piCongrLeft
    (fun _ : Direction N => noiseLaw) (noiseIndex N)
  exact he.comp hc

theorem continuous_euclideanRows (N : ℕ) :
    Continuous (fun x : ContainerPath N => fun i => containerParticlePath N x i) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ContainerPath N × Time => z.1 z.2 i)
  fun_prop

theorem normalized_bridge_rows (N : ℕ) (β : Duration) (X Y : Start N) :
    (normalizedEuclideanBridge N β X Y).map
      (fun x => fun i => containerParticlePath N x i) =
      Measure.pi (fun i =>
        (normalizedEuclideanBridge 1 β (fun _ => X i) (fun _ => Y i)).map
          (fun x => containerParticlePath 1 x 0)) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise 1) := by unfold independentNoise; infer_instance
  let F (i : Fin N) (ω : Direction 1 → Noise) : C(Time, R3) :=
    containerParticlePath 1 (euclideanPaths 1 β (fun _ => X i) (fun _ => Y i) ω) 0
  have hF (i : Fin N) : Measurable (F i) :=
    ((continuous_apply 0).comp (continuous_euclideanRows 1)).measurable.comp
      (measurable_euclideanPaths 1 β (fun _ => X i) (fun _ => Y i))
  have hflat := flattenNoise_preserving N
  unfold normalizedEuclideanBridge
  rw [Measure.map_map (continuous_euclideanRows N).measurable
    (measurable_euclideanPaths N β X Y), ← hflat.map_eq,
    Measure.map_map
      ((continuous_euclideanRows N).measurable.comp (measurable_euclideanPaths N β X Y))
      hflat.measurable]
  have hsingle (i : Fin N) :
      (independentNoise 1).map (F i) =
      ((independentNoise 1).map (euclideanPaths 1 β (fun _ => X i) (fun _ => Y i))).map
        (fun x => containerParticlePath 1 x 0) := by
    exact (Measure.map_map
      (g := fun x : ContainerPath 1 => containerParticlePath 1 x 0)
      (f := euclideanPaths 1 β (fun _ => X i) (fun _ => Y i))
      ((continuous_apply 0).comp (continuous_euclideanRows 1)).measurable
      (measurable_euclideanPaths 1 β (fun _ => X i) (fun _ => Y i))).symm
  trans (Measure.pi fun _ : Fin N => independentNoise 1).map
    (fun ω i => F i (ω i))
  · rfl
  · rw [Measure.pi_map_pi (fun i => (hF i).aemeasurable)]
    exact congrArg Measure.pi (funext hsingle)

theorem pi_smul_probability {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (c : I → ℝ≥0∞) (hc : ∀ i, c i ≠ ⊤) :
    Measure.pi (fun i => c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  let : ∀ i, IsFiniteMeasure (c i • μ i) := fun i => by
    constructor
    simpa only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using (hc i).lt_top
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]

theorem euclidean_bridge_rows (N : ℕ) (β : Duration) (X Y : Start N) :
    (euclideanBridge N β X Y).map
      (fun x => fun i => containerParticlePath N x i) =
      Measure.pi (fun i =>
        (euclideanBridge 1 β (fun _ => X i) (fun _ => Y i)).map
          (fun x => containerParticlePath 1 x 0)) := by
  let μ (i : Fin N) :=
    (normalizedEuclideanBridge 1 β (fun _ => X i) (fun _ => Y i)).map
      (fun x => containerParticlePath 1 x 0)
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    let := (OAIBridge.euclidean_endpoint 1 β (fun _ => X i) (fun _ => Y i)).1
    dsimp only [μ]
    infer_instance
  have hm : Measurable (fun x : ContainerPath 1 => containerParticlePath 1 x 0) :=
    ((continuous_apply 0).comp (continuous_euclideanRows 1)).measurable
  simp_rw [euclideanBridge, Measure.map_smul _ hm.aemeasurable]
  rw [Measure.map_smul _ (continuous_euclideanRows N).measurable.aemeasurable,
    normalized_bridge_rows]
  simp only [endpointWeight, Fin.prod_univ_one]
  exact (pi_smul_probability μ
    (fun i => ENNReal.ofReal (heatDensity β (Y i - X i))) (fun _ => ENNReal.ofReal_ne_top)).symm

theorem pi_sum_rows {I X : Type*} [Countable I] [MeasurableSpace X] (N : ℕ)
    (ν : Fin N → I → Measure X) [∀ i k, SigmaFinite (ν i k)]
    [∀ i, SigmaFinite (Measure.sum (ν i))] :
    Measure.pi (fun i => Measure.sum (ν i)) =
      Measure.sum (fun k : Fin N → I => Measure.pi (fun i => ν i (k i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [Measure.pi_pi, Measure.sum_apply _ (hs _)]
  exact SFLean.Full.W.SLW042.tsum_fin_prod N (fun i k => ν i k (s i))

def projectRow (L : Length) (ω : C(Time, R3)) : C(Time, Torus L) :=
  ⟨fun t => project L (ω t), by unfold project; fun_prop⟩

theorem continuous_projectRow (L : Length) : Continuous (projectRow L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => project L (z.1 z.2))
  unfold project
  fun_prop

theorem continuous_torusRows (N : ℕ) (L : Length) :
    Continuous (fun x : ConfigurationPath N L => fun i => particlePath N L x i) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ConfigurationPath N L × Time => z.1 z.2 i)
  fun_prop

theorem euclidean_projected_rows (N : ℕ) (L : Length) (β : Duration) (X Y : Start N) :
    ((euclideanBridge N β X Y).map (projectedPath N L)).map
      (fun x i => particlePath N L x i) =
      Measure.pi (fun i =>
        ((euclideanBridge 1 β (fun _ => X i) (fun _ => Y i)).map (projectedPath 1 L)).map
          (fun x => particlePath 1 L x 0)) := by
  let μ (i : Fin N) :=
    (euclideanBridge 1 β (fun _ => X i) (fun _ => Y i)).map
      (fun x => containerParticlePath 1 x 0)
  let : ∀ i, IsFiniteMeasure (μ i) := fun i => by
    let := SFLean.Full.W.PATH012.euclideanBridge_finite 1 β (fun _ => X i) (fun _ => Y i)
    dsimp only [μ]
    infer_instance
  have hp := (SFLean.Full.W.PATH012.continuous_projectedPath N L).measurable
  have hps := (SFLean.Full.W.PATH012.continuous_projectedPath 1 L).measurable
  have hr := (continuous_torusRows N L).measurable
  have hrs : Measurable (fun x : ConfigurationPath 1 L => particlePath 1 L x 0) :=
    ((continuous_apply 0).comp (continuous_torusRows 1 L)).measurable
  have heuc : Measurable (fun x : ContainerPath 1 => containerParticlePath 1 x 0) :=
    ((continuous_apply 0).comp (continuous_euclideanRows 1)).measurable
  have hproj : Measurable (fun ω : Fin N → C(Time, R3) => fun i => projectRow L (ω i)) :=
    Measurable.of_eval fun i => (continuous_projectRow L).measurable.comp (measurable_pi_apply i)
  rw [Measure.map_map hr hp]
  trans ((euclideanBridge N β X Y).map
    (fun x i => containerParticlePath N x i)).map
      (fun ω i => projectRow L (ω i))
  · rw [Measure.map_map hproj (continuous_euclideanRows N).measurable]
    rfl
  · rw [euclidean_bridge_rows]
    change (Measure.pi μ).map (fun ω i => projectRow L (ω i)) = _
    rw [Measure.pi_map_pi (fun _ => (continuous_projectRow L).measurable.aemeasurable)]
    apply congrArg Measure.pi
    funext i
    rw [Measure.map_map hrs hps]
    dsimp only [μ]
    rw [Measure.map_map (continuous_projectRow L).measurable heuc]
    rfl

def rowTorusBridge (L : Length) (β : Duration) (x y : R3) : Measure C(Time, Torus L) :=
  (torusBridge 1 L β (fun _ => x) (fun _ => y)).map
    (fun ω => particlePath 1 L ω 0)

def rowTorusSector (L : Length) (β : Duration) (x y : R3) (k : Fin 3 → ℤ) :
    Measure C(Time, Torus L) :=
  ((euclideanBridge 1 β (fun _ => x) (fun _ => y + L.val • integerVector k)).map
    (projectedPath 1 L)).map (fun ω => particlePath 1 L ω 0)

theorem rowTorusBridge_eq_sum (L : Length) (β : Duration) (x y : R3) :
    rowTorusBridge L β x y = Measure.sum (rowTorusSector L β x y) := by
  have hm : Measurable (fun ω : ConfigurationPath 1 L => particlePath 1 L ω 0) :=
    ((continuous_apply 0).comp (continuous_torusRows 1 L)).measurable
  unfold rowTorusBridge torusBridge
  rw [Measure.map_sum hm.aemeasurable]
  trans Measure.sum (fun k : Sector 1 => rowTorusSector L β x y (k 0))
  · apply congrArg Measure.sum
    funext k
    have hk : liftedEndpoint 1 L (fun _ => y) k =
        fun _ => y + L.val • integerVector (k 0) := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simp only [liftedEndpoint, hi]
    rw [hk]
    rfl
  · exact Measure.sum_comp_equiv (Equiv.funUnique (Fin 1) (Fin 3 → ℤ))
      (rowTorusSector L β x y)

theorem rowTorusBridge_finite (L : Length) (β : Duration) (x y : R3) :
    IsFiniteMeasure (rowTorusBridge L β x y) := by
  let := SFLean.Full.W.SLW042.torusBridge_finite 1 L β (fun _ => x) (fun _ => y)
  unfold rowTorusBridge
  infer_instance

theorem rowTorusSector_finite (L : Length) (β : Duration) (x y : R3) (k : Fin 3 → ℤ) :
    IsFiniteMeasure (rowTorusSector L β x y k) := by
  let := SFLean.Full.W.PATH012.euclideanBridge_finite 1 β (fun _ => x)
    (fun _ => y + L.val • integerVector k)
  unfold rowTorusSector
  infer_instance

theorem torus_bridge_rows (N : ℕ) (L : Length) (β : Duration) (X Y : Start N) :
    (torusBridge N L β X Y).map (fun ω i => particlePath N L ω i) =
      Measure.pi (fun i => rowTorusBridge L β (X i) (Y i)) := by
  let ν (i : Fin N) := rowTorusSector L β (X i) (Y i)
  let : ∀ i k, IsFiniteMeasure (ν i k) := fun i k => rowTorusSector_finite L β _ _ k
  let : ∀ i, IsFiniteMeasure (Measure.sum (ν i)) := fun i => by
    dsimp only [ν]
    rw [← rowTorusBridge_eq_sum]
    exact rowTorusBridge_finite L β _ _
  rw [torusBridge, Measure.map_sum (continuous_torusRows N L).measurable.aemeasurable]
  simp_rw [euclidean_projected_rows]
  change Measure.sum (fun k : Fin N → Fin 3 → ℤ => Measure.pi (fun i => ν i (k i))) = _
  rw [← pi_sum_rows N ν]
  exact congrArg Measure.pi (funext fun i => (rowTorusBridge_eq_sum L β (X i) (Y i)).symm)

end SFLean.Full.W.LTX020
