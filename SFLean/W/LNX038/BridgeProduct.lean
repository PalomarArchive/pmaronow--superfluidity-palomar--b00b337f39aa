module

public import SFLean.W.LNX038.Coordinates
public import SFLean.W.PATH006.BridgeMarginal

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX038

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem bridge_probability (δ : Duration) (y z : R3) :
    IsProbabilityMeasure (bridgeLaw δ y z) := by
  let : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  let : IsProbabilityMeasure (SFLean.Full.Defs.Paths.independentNoise 1) := by
    unfold SFLean.Full.Defs.Paths.independentNoise
    infer_instance
  unfold bridgeLaw SFLean.Full.Defs.Paths.singleBridge
    SFLean.Full.Defs.Paths.normalizedEuclideanBridge
  infer_instance

theorem bridge_finite (δ : Duration) (y z : R3) :
    IsFiniteMeasure (bridgeMeasure δ y z) := by
  let := bridge_probability δ y z
  unfold bridgeMeasure
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem rowKernel_finite (p : Parameters) (E : Exposed p) (i j : Row p) :
    IsFiniteMeasure (rowKernel p E i j) := by
  let := bridge_finite (delta p) (E.1.1 i) (E.1.2 j)
  unfold rowKernel
  infer_instance

theorem referenceRow_finite (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) :
    IsFiniteMeasure (referenceRow p E π i) := by
  unfold referenceRow
  split_ifs
  · exact rowKernel_finite p E i (π i)
  · infer_instance

theorem matchingMeasure_finite (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) : IsFiniteMeasure (matchingMeasure p E π) := by
  let := referenceRow_finite p E π
  unfold matchingMeasure
  split_ifs
  · exact Measure.isFiniteMeasure_map _ _
  · infer_instance

theorem matchingRaw_finite (p : Parameters) (E : Exposed p) :
    IsFiniteMeasure (matchingRaw p E) := by
  let := matchingMeasure_finite p E
  unfold matchingRaw
  infer_instance

theorem normalizer_finite (p : Parameters) (E : Exposed p) : Xi p E < ⊤ := by
  let := matchingRaw_finite p E
  exact measure_lt_top _ _

theorem normalizer_finite_holds : NormalizerFiniteStatement := by
  intro p _ E _
  exact normalizer_finite p E

open SFLean.Full.Defs.Paths in
def groupedNoise (N : ℕ) (ω : Direction N → Noise) (i : Fin N) : Direction 1 → Noise :=
  fun d => ω (i, d.2)

open SFLean.Full.Defs.Paths in
theorem groupedNoise_law (N : ℕ) :
    (independentNoise N).map (groupedNoise N) =
      Measure.pi (fun _ : Fin N => independentNoise 1) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have hinj : Function.Injective
      (fun q : Fin N × Direction 1 => (q.1, q.2.2)) := by
    intro q q' he
    have hi := congrArg Prod.fst he
    have hc := congrArg Prod.snd he
    exact Prod.ext hi (Prod.ext (Subsingleton.elim _ _) hc)
  have hflat : (independentNoise N).map
      (fun ω : Direction N → Noise => fun q : Fin N × Direction 1 => ω (q.1, q.2.2)) =
        Measure.pi (fun _ : Fin N × Direction 1 => noiseLaw) := by
    simpa only [independentNoise, Measure.infinitePi_eq_pi] using
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Direction N => noiseLaw) hinj)
  have hcur := Measure.infinitePi_map_curry
    (fun (_ : Fin N) (_ : Direction 1) => noiseLaw)
  simp only [Measure.infinitePi_eq_pi] at hcur
  rw [← hflat, Measure.map_map] at hcur
  · exact hcur
  all_goals fun_prop

def rowPaths {N : ℕ} (x : ConfigurationPath N) : Fin N → Path := fun i => particle x i

theorem continuous_rowPaths (N : ℕ) : Continuous (rowPaths (N := N)) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : ConfigurationPath N × Time => q.1 q.2 i)
  fun_prop

open SFLean.Full.Defs.Paths in
theorem normalizedBridge_rows (N : ℕ) (δ : NCRI.Duration) (X Y : Start N) :
    (normalizedEuclideanBridge N δ X Y).map rowPaths =
      Measure.pi (fun i => NCRI.bridgeLaw δ (X i) (Y i)) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise 1) := by
    unfold independentNoise
    infer_instance
  let R (i : Fin N) (ω : Direction 1 → Noise) : Path :=
    containerParticlePath 1 (euclideanPaths 1 δ (fun _ => X i) (fun _ => Y i) ω) 0
  have hR (i : Fin N) : Measurable (R i) :=
    (SFLean.Full.W.PATH006.continuous_particle 1 0).measurable.comp
      (measurable_euclideanPaths 1 δ _ _)
  have hmap (i : Fin N) : (independentNoise 1).map (R i) = NCRI.bridgeLaw δ (X i) (Y i) := by
    unfold NCRI.bridgeLaw singleBridge normalizedEuclideanBridge
    rw [Measure.map_map (SFLean.Full.W.PATH006.continuous_particle 1 0).measurable
      (measurable_euclideanPaths 1 δ _ _)]
    rfl
  have hprob (i : Fin N) : IsProbabilityMeasure ((independentNoise 1).map (R i)) := by
    rw [hmap]
    exact bridge_probability δ (X i) (Y i)
  let := hprob
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin N => independentNoise 1)
    (f := R) (fun i => (hR i).aemeasurable)
  have hjoint : Measurable (fun ω : Fin N → (Direction 1 → Noise) => fun i => R i (ω i)) :=
    Measurable.of_eval fun i => (hR i).comp (measurable_pi_apply i)
  rw [← groupedNoise_law N, Measure.map_map hjoint (by unfold groupedNoise; fun_prop)] at hpi
  simp_rw [hmap] at hpi
  unfold normalizedEuclideanBridge
  rw [Measure.map_map (continuous_rowPaths N).measurable (measurable_euclideanPaths N δ X Y)]
  exact hpi

theorem product_smul {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (c : I → ℝ≥0∞) (hc : ∀ i, c i ≠ ⊤) :
    Measure.pi (fun i => c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  let (i : I) := Measure.smul_finite (μ i) (hc i)
  apply Measure.pi_eq
  intro s _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]

open SFLean.Full.Defs.Paths in
theorem euclideanBridge_rows (N : ℕ) (δ : NCRI.Duration) (X Y : Start N) :
    (euclideanBridge N δ X Y).map rowPaths =
      Measure.pi (fun i => bridgeMeasure δ (X i) (Y i)) := by
  let (i : Fin N) := bridge_probability δ (X i) (Y i)
  rw [euclideanBridge, Measure.map_smul _ (continuous_rowPaths N).measurable.aemeasurable,
    normalizedBridge_rows]
  symm
  exact product_smul (fun i => NCRI.bridgeLaw δ (X i) (Y i))
    (fun i => ENNReal.ofReal (heatDensity δ (Y i-X i))) (fun _ => ENNReal.ofReal_ne_top)

end SFLean.Full.W.LNX038
