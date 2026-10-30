module

public import SFLean.W.SLW037.RawBounds
public import SFLean.W.PATH001.AreaMidpoint
public import SFLean.W.PATH002.AreaIncrementBound
public import SFLean.W.PATH003.AreaConvergence
public import SFLean.W.PATH004.EndpointBound
public import SFLean.W.PATH005.Normalizer
public import SFLean.W.PATH006.ContainerBounds
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH007.AreaIncrement
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH013.Winding
public import SFLean.Full.Defs.Paths.LiftNodes
public import SFLean.W.PATH020.HeadTail
public import SFLean.W.PATH021.SeriesSmallBall
public import SFLean.W.PATH022.Head
public import SFLean.W.PATH022.Tail
public import SFLean.W.PATH023.NormalizerPositive
public import SFLean.W.PATH024.Normalizer

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW037
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] torusBridge euclideanBridge representative

theorem bridge_small_ball : BridgeSmallBallStatement :=
  SFLean.Full.W.PATH021.SeriesSmallBallStatement_holds OAIBridge.gaussian_series
    SFLean.Full.W.PATH022.SeriesTailControlStatement_holds
    SFLean.Full.W.PATH022.SeriesHeadSmallStatement_holds
    SFLean.Full.W.PATH020.SeriesHeadTailIndependentStatement_holds

theorem area_endpoint_estimates (s : Duration) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y o : R3, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖o‖ ≤ R →
      MemLp (singleArea o) 2 (singleBridge s x y) ∧
      (∫⁻ z, ENNReal.ofReal (‖singleArea o z‖ ^ 2) ∂singleBridge s x y) ≤
        ENNReal.ofReal C :=
  SFLean.Full.W.PATH004.AreaEndpointBoundStatement_holds
    SFLean.Full.W.PATH007.AreaBorelStatement_holds
    SFLean.Full.W.PATH001.AreaMidpointStatement_holds
    SFLean.Full.W.PATH007.AreaIncrementIdentityStatement_holds
    SFLean.Full.W.PATH002.AreaIncrementBoundStatement_holds
    SFLean.Full.W.PATH003.AreaConvergenceStatement_holds s R hR

theorem torus_normalizer_ne_zero (N : ℕ) (L : Length) (a : ℝ)
    (hs : TorusStanding N L a) (β : Duration) : partition N L a β ≠ 0 :=
  SFLean.Full.W.PATH023.NormalizerPositiveStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds bridge_small_ball N L a β hs

theorem container_normalizer_ne_zero (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hs : ContainerStanding N L a Ω) (β : Duration) : containerPartition N L a Ω β ≠ 0 :=
  (SFLean.Full.W.PATH005.ContainerNormalizerStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds bridge_small_ball
    N L a Ω β hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2).1

theorem torus_cut_finite (N : ℕ) (L : Length) (a : ℝ) :
    IsFiniteMeasure (cutMeasure (torusGas N L a)) := by
  haveI : IsFiniteMeasure (startLaw N L) := ⟨SFLean.Full.W.PATH024.startLaw_finite N L⟩
  haveI : IsFiniteMeasure (torusLebesgue N L) := by
    change IsFiniteMeasure ((startLaw N L).map (projectConfiguration N L))
    infer_instance
  change IsFiniteMeasure ((torusLebesgue N L).restrict (allowed N L a))
  infer_instance

theorem container_cut_finite (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (o : R3)
    (hΩ : Bornology.IsBounded Ω) : IsFiniteMeasure (cutMeasure (containerGas N L a Ω o)) :=
  ⟨(SFLean.Full.W.PATH006.finite_start_mass N L a Ω hΩ).lt_top⟩

theorem torus_bridge_mass_bound (N : ℕ) (L : Length) (s : Duration) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ Y Z : Start N, torusBridge N L s Y Z univ ≤ B := by
  obtain ⟨C, _, hC⟩ := SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds L s
  refine ⟨ENNReal.ofReal C ^ N, ENNReal.pow_lt_top ENNReal.ofReal_lt_top, ?_⟩
  intro Y Z
  have hm (k : Sector N) :
      ((euclideanBridge N s Y (liftedEndpoint N L Z k)).map (projectedPath N L)) univ =
        endpointWeight N s Y (liftedEndpoint N L Z k) := by
    haveI := (OAIBridge.euclidean_endpoint N s Y (liftedEndpoint N L Z k)).1
    rw [Measure.map_apply (SFLean.Full.W.PATH013.measurable_projectedPath N L)
      MeasurableSet.univ, preimage_univ]
    simp [euclideanBridge]
  simp only [torusBridge, Measure.sum_apply _ MeasurableSet.univ, hm,
    endpointWeight, liftedEndpoint, add_sub_right_comm]
  rw [SFLean.Full.W.PATH024.tsum_fin_prod N (fun i k =>
    ENNReal.ofReal (heatDensity s (Z i - Y i + L.val • integerVector k)))]
  calc
    _ ≤ ∏ _i : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun _ _ => hC _
    _ = _ := by simp

theorem container_bridge_mass_bound (N : ℕ) (s : Duration) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ Y Z : Start N, euclideanBridge N s Y Z univ ≤ B := by
  refine ⟨SFLean.Full.W.PATH006.densityBound N s,
    (SFLean.Full.W.PATH006.densityBound_ne_top N s).lt_top, ?_⟩
  intro Y Z
  haveI := (OAIBridge.euclidean_endpoint N s Y Z).1
  simpa [euclideanBridge] using SFLean.Full.W.PATH006.endpointWeight_le N s Y Z

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem measurable_torus_raw (N : ℕ) (L : Length) (a : ℝ) (s : Duration) :
    Measurable (rawSlab (torusGas N L a) s) := by
  apply measurable_rawSlab (torusGas N L a) s
  · change Measurable (fun c : Config N (Torus L) × Config N (Torus L) =>
      torusBridge N L s (representative N L c.1) (representative N L c.2))
    have hp : Measurable (fun c : Config N (Torus L) × Config N (Torus L) =>
        (representative N L c.1, representative N L c.2)) :=
      ((SFLean.Full.W.PATH024.measurable_representative N L).comp measurable_fst).prodMk
        ((SFLean.Full.W.PATH024.measurable_representative N L).comp measurable_snd)
    exact (SFLean.Full.W.PATH024.measurable_torusBridge
      SFLean.Full.W.PATH024.measurable_euclideanBridge N L s).comp hp
  · exact (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet

theorem measurable_container_raw (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (o : R3)
    (hΩ : IsOpen Ω) (s : Duration) : Measurable (rawSlab (containerGas N L a Ω o) s) :=
  measurable_rawSlab _ s (SFLean.Full.W.PATH024.measurable_euclideanBridge N s)
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet

end SFLean.Full.W.SLW037
