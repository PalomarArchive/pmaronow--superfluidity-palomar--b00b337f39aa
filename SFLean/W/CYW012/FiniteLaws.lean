module

public import SFLean.W.CYW012.StartSplit

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CYW012
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem startLaw_finite (N : ℕ) (L : Length) : IsFiniteMeasure (startLaw N L) := by
  let K : Set R3 := (WithLp.toLp 2) '' (Set.univ.pi (fun _ : Fin 3 => Icc 0 L.val))
  have hK : IsCompact K :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).image (PiLp.continuous_toLp 2 _)
  have hsub : {x : R3 | ∀ c, x c ∈ Ico 0 L.val} ⊆ K := by
    intro x hx
    refine ⟨x.ofLp, ?_, rfl⟩
    exact fun c _ => ⟨(hx c).1, (hx c).2.le⟩
  let : IsFiniteMeasureOnCompacts euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  let : IsFiniteMeasure (euclideanLebesgue.restrict {x : R3 | ∀ c, x c ∈ Ico 0 L.val}) := by
    apply isFiniteMeasure_restrict.mpr
    exact ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hsub)
  rw [startLaw_pi]
  infer_instance

theorem noiseLaw_probability : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

theorem normalizedBridge_probability (N : ℕ) (β : Duration) (X Y : Start N) :
    IsProbabilityMeasure (normalizedEuclideanBridge N β X Y) := by
  let := noiseLaw_probability
  let : IsProbabilityMeasure (independentNoise N) := by
    unfold independentNoise
    infer_instance
  unfold normalizedEuclideanBridge
  infer_instance

theorem heatDensity_le (β : Duration) (d : R3) :
    heatDensity β d ≤ Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ) := by
  unfold heatDensity
  have hb : 0 < β.val := β.property
  apply mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem euclideanBridge_mass_le (N : ℕ) (β : Duration) (X Y : Start N) :
    euclideanBridge N β X Y univ ≤
      ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) ^ N := by
  let := normalizedBridge_probability N β X Y
  simp only [euclideanBridge, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  unfold endpointWeight
  calc
    _ ≤ ∏ _i : Fin N, ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) :=
      Finset.prod_le_prod (fun _ _ => ENNReal.ofReal_le_ofReal (heatDensity_le β _))
    _ = _ := by simp

theorem sectorLaw_finite (hk : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    IsFiniteMeasure (sectorLaw N L β π k) := by
  let f : Start N → Measure (Sample N L) := fun X =>
    (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
      (fun x => (⟨π, π.bijective⟩, projectedPath N L x))
  have hp : Measurable (fun x : ContainerPath N =>
      ((⟨π, π.bijective⟩, projectedPath N L x) : Sample N L)) := by
    apply measurable_const.prodMk
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
    unfold projectConfiguration project
    fun_prop
  have hf : Measurable f := by
    have hxy : Measurable (fun X : Start N =>
        (X, liftedEndpoint N L (fun i => X (π i)) k)) := by
      apply Measurable.prodMk measurable_id
      apply Continuous.measurable
      unfold liftedEndpoint
      fun_prop
    have hb : Measurable (fun X : Start N =>
        euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)) :=
      Measurable.comp (g := fun p : Start N × Start N => euclideanBridge N β p.1 p.2)
        (f := fun X : Start N => (X, liftedEndpoint N L (fun i => X (π i)) k))
        (hk N β) hxy
    exact Measurable.comp
      (g := fun μ : Measure (ContainerPath N) => μ.map
        (fun x => ((⟨π, π.bijective⟩, projectedPath N L x) : Sample N L)))
      (f := fun X : Start N =>
        euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k))
      (Measure.measurable_map _ hp) hb
  let := startLaw_finite N L
  constructor
  change (startLaw N L).bind f univ < ⊤
  rw [Measure.bind_apply MeasurableSet.univ hf.aemeasurable]
  calc
    _ ≤ ∫⁻ _X, ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) ^ N
        ∂startLaw N L := by
      apply lintegral_mono
      intro X
      dsimp [f]
      rw [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ]
      exact euclideanBridge_mass_le N β X _
    _ < ⊤ := by simp [ENNReal.mul_lt_top]

theorem permutationPathLaw_sfinite (hk : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) :
    SFinite (permutationPathLaw N L β π) := by
  let (k : Sector N) := sectorLaw_finite hk N L β π k
  unfold permutationPathLaw permutationLaw
  infer_instance

end SFLean.Full.W.CYW012
