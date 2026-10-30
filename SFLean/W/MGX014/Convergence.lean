module

public import SFLean.Full.Magnetic.AreaInputs
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.Full.Area.GaussianAssembly
public import SFLean.W.ARW004.Polygon
public import SFLean.W.ARW046.SeriesGrid
public import SFLean.W.ARW047.SeriesMidpoint
public import SFLean.W.ARW048.CoefficientBlocks
public import SFLean.W.ARW049.ChordMoments
public import SFLean.W.ARW050.IncrementMoments
public import SFLean.W.ARW052.SummableIncrements
public import SFLean.W.ARW053.Summation
public import SFLean.W.ARW055.Coarse
public import SFLean.W.ARW055.Increment
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH007.AreaIncrement

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX014
open SFLean.Full.Defs.Paths SFLean.Full.Area

/-- The scalar Gaussian-series construction has its fixed vector area limit. -/
theorem wiener_convergence : WienerConvergenceStatement := by
  have hD := ARW050.IncrementMomentsStatement_holds
    ARW048.CoefficientBlocksStatement_holds ARW055.CoarseChordStatement_holds
    ARW046.SeriesGridStatement_holds ARW055.SeriesIncrementStatement_holds
    ARW047.SeriesMidpointStatement_holds OAIBridge.gaussian_series
    PATH007.AreaIncrementIdentityStatement_holds ARW049.WienerChordMomentsStatement_holds
  have hnorm := increment_norms_of_moments hD
  exact ARW053.SummationLimitStatement_holds PATH007.AreaBorelStatement_holds
    (dyadic_reference ARW004.PolygonReferenceStatement_holds dyadic_polygon)
    OAIBridge.gaussian_series hnorm (ARW052.SummableIncrementNormsStatement_holds hnorm)

/-- Combine three scalar continuous paths using the Euclidean norm. -/
def vectorPath (w : Fin 3 → C(Time, ℝ)) : C(Time, R3) :=
  ⟨fun s => WithLp.toLp 2 (fun c => w c s), by fun_prop⟩

theorem continuous_vectorPath : Continuous vectorPath := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Fin 3 → C(Time, ℝ)) × Time =>
    WithLp.toLp 2 (fun c => p.1 c p.2))
  fun_prop

theorem vectorPath_law :
    (Measure.pi (fun _ : Fin 3 => wiener)).map vectorPath = wiener3 := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure wiener := by unfold wiener; infer_instance
  have hm : Measurable (fun ξ : Noise3 => fun c => wienerPath (ξ c)) :=
    Measurable.of_eval fun c => measurable_wienerPath.comp (measurable_pi_apply c)
  unfold wiener3
  change _ = noise3Law.map
    (vectorPath ∘ (fun ξ : Noise3 => fun c => wienerPath (ξ c)))
  rw [← Measure.map_map continuous_vectorPath.measurable hm]
  congr 1
  exact (Measure.pi_map_pi (fun _ : Fin 3 => measurable_wienerPath.aemeasurable)).symm

theorem coordinate_triple_law (N : ℕ) (i : Fin N) :
    (SFLean.Full.Magnetic.coordinateWiener N).map
      (fun w c => w (i,c)) = Measure.pi (fun _ : Fin 3 => wiener) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure wiener := by unfold wiener; infer_instance
  have hi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Direction N => wiener)
    (X := fun _ w => w) (fun _ => measurable_id.aemeasurable)
  have hinj : Function.Injective (fun c : Fin 3 => (i,c)) := by
    intro c d h
    exact congrArg Prod.snd h
  have h := (hi.precomp hinj).map_fun_eq_pi_map
    (fun c => (measurable_pi_apply (i,c)).aemeasurable)
  simpa only [SFLean.Full.Magnetic.coordinateWiener,
    (measurePreserving_eval (fun _ : Direction N => wiener) _).map_eq] using h

theorem particle_vector_law (N : ℕ) (i : Fin N) :
    (SFLean.Full.Magnetic.coordinateWiener N).map
      (fun w => vectorPath (fun c => w (i,c))) = wiener3 := by
  change (SFLean.Full.Magnetic.coordinateWiener N).map
    (vectorPath ∘ (fun w c => w (i,c))) = _
  rw [← Measure.map_map continuous_vectorPath.measurable (by fun_prop),
    coordinate_triple_law, vectorPath_law]

/-- Scaling and translation preserve convergence of the left-dyadic sums. -/
theorem converges_affinePath (c : ℝ) (v : R3) (x : Path) (hx : converges 0 x) :
    converges 0 (affinePath c v x) := by
  obtain ⟨u, hu⟩ := hx
  have hsum (m : ℕ) : singleLeftSum m v (affinePath c v x) =
      c ^ 2 • singleLeftSum m 0 x := by
    rw [dyadic_polygon, dyadic_polygon]
    change polygonSum (fun k => c • dyadicPolygon m x k + v) v = _
    simpa only [smul_zero, zero_add] using
      ARW004.PolygonSimilarityStatement_holds (2^m) (dyadicPolygon m x) 0 v c
  have hc : converges v (affinePath c v x) := by
    refine ⟨c ^ 2 • u, ?_⟩
    simpa only [hsum] using hu.const_smul (c ^ 2)
  exact (limit_reference
    (dyadic_reference ARW004.PolygonReferenceStatement_holds dyadic_polygon)
    v 0 (affinePath c v x)).1.mpr hc

theorem ae_particle_converges (N : ℕ) (i : Fin N) :
    ∀ᵐ w ∂SFLean.Full.Magnetic.coordinateWiener N,
      converges 0 (vectorPath (fun c => w (i,c))) := by
  have hp : ∀ᵐ x ∂wiener3, converges 0 x := by
    filter_upwards [wiener_convergence.1] with x hx
    exact ⟨singleArea 0 x, hx.2 0⟩
  have hm : Measurable (fun w : Direction N → C(Time, ℝ) =>
      vectorPath (fun c => w (i,c))) :=
    continuous_vectorPath.measurable.comp (by fun_prop)
  have hpres : MeasurePreserving (fun w => vectorPath (fun c => w (i,c)))
      (SFLean.Full.Magnetic.coordinateWiener N) wiener3 :=
    ⟨hm, particle_vector_law N i⟩
  exact hpres.quasiMeasurePreserving.ae hp

theorem particle_trajectory_eq (N : ℕ) (t : ℝ) (X : Start N)
    (w : Direction N → C(Time, ℝ)) (i : Fin N) :
    containerParticlePath N (SFLean.Full.Magnetic.euclideanTrajectory N t X w) i =
      affinePath (Real.sqrt (2*t)) (X i) (vectorPath (fun c => w (i,c))) := by
  ext s c
  change X i c + Real.sqrt (2*t) * w (i,c) s =
    Real.sqrt (2*t) * w (i,c) s + X i c
  ring

theorem N3ConvergenceStatement_holds : SFLean.Full.Magnetic.N3ConvergenceStatement := by
  intro N t X _ht
  have hall : ∀ᵐ w ∂SFLean.Full.Magnetic.coordinateWiener N,
      ∀ i, converges 0 (vectorPath (fun c => w (i,c))) :=
    ae_all_iff.mpr (ae_particle_converges N)
  filter_upwards [hall] with w hw
  intro i
  change converges 0
    (containerParticlePath N (SFLean.Full.Magnetic.euclideanTrajectory N t X w) i)
  rw [particle_trajectory_eq]
  exact converges_affinePath (Real.sqrt (2*t)) (X i) _ (hw i)

end SFLean.Full.W.MGX014
