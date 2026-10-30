module

public import SFLean.Full.Defs.Paths.Geometry
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-! Gaussian-series formulas copied from openai/math@1581d4cb,
OAI/Analysis/HardSphere/Bridges/Index.lean, Apache-2.0.
The scalar construction has coordinate variance s. Physical paths multiply
its pinned bridge by √(2β), giving generator Δ.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Defs.Paths

abbrev Index := Unit ⊕ (Σ n : ℕ, Fin (2 ^ n))
abbrev Noise := Index → ℝ

def noiseLaw : Measure Noise :=
  Measure.infinitePi (fun _ : Index => ProbabilityTheory.gaussianReal 0 1)
def tent (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) : ℝ :=
  max 0 (1 - |(2 : ℝ) ^ (n + 1) * t - (2 * (k : ℝ) + 1)|)
def tentMap (n : ℕ) (k : Fin (2 ^ n)) : C(Time, ℝ) :=
  ⟨fun t => tent n k t, by unfold tent; fun_prop⟩
def amplitude (n : ℕ) : ℝ := (1/2 : ℝ) * (Real.sqrt 2)⁻¹ ^ n
def level (n : ℕ) (ω : Noise) : C(Time, ℝ) :=
  amplitude n • ∑ k : Fin (2 ^ n), ω (.inr ⟨n, k⟩) • tentMap n k
def timeMap : C(Time, ℝ) := ⟨fun t => t.val, continuous_subtype_val⟩
def wienerPath (ω : Noise) : C(Time, ℝ) :=
  ω (.inl ()) • timeMap + ∑' n, level n ω
def wiener : Measure C(Time, ℝ) := noiseLaw.map wienerPath
def bridge (ω : Noise) : C(Time, ℝ) :=
  wienerPath ω - wienerPath ω oneTime • timeMap
def bridgeLaw : Measure C(Time, ℝ) := noiseLaw.map bridge
def independentNoise (N : ℕ) : Measure (Direction N → Noise) :=
  Measure.pi (fun _ => noiseLaw)

/-- Endpoint bridge in rescaled time; physical covariance is 2(min(s,t)-st/β). -/
def euclideanPaths (N : ℕ) (β : Duration) (X Y : Start N)
    (ω : Direction N → Noise) : ContainerPath N :=
  ⟨fun t i => WithLp.toLp 2 (fun c =>
    X i c + t.val * (Y i c - X i c) + Real.sqrt (2 * β.val) * bridge (ω (i,c)) t),
    by fun_prop⟩
def normalizedEuclideanBridge (N : ℕ) (β : Duration) (X Y : Start N) :
    Measure (ContainerPath N) :=
  (independentNoise N).map (euclideanPaths N β X Y)
def heatDensity (β : Duration) (d : R3) : ℝ :=
  Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ) *
    Real.exp (-‖d‖ ^ 2 / (4 * β.val))
def endpointWeight (N : ℕ) (β : Duration) (X Y : Start N) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (heatDensity β (Y i - X i))
def euclideanBridge (N : ℕ) (β : Duration) (X Y : Start N) : Measure (ContainerPath N) :=
  endpointWeight N β X Y • normalizedEuclideanBridge N β X Y
def projectedPath (N : ℕ) (L : Length) (x : ContainerPath N) : ConfigurationPath N L :=
  ⟨fun t => projectConfiguration N L (x t), by unfold projectConfiguration project; fun_prop⟩
def liftedEndpoint (N : ℕ) (L : Length) (Y : Start N) (k : Sector N) : Start N :=
  fun i => Y i + L.val • integerVector (k i)

/-- Sum over every lift of the endpoint; X and Y are real representatives. -/
def torusBridge (N : ℕ) (L : Length) (β : Duration) (X Y : Start N) :
    Measure (ConfigurationPath N L) :=
  Measure.sum (fun k : Sector N =>
    (euclideanBridge N β X (liftedEndpoint N L Y k)).map (projectedPath N L))

theorem measurable_wienerPath : Measurable wienerPath := by
  unfold wienerPath
  apply Measurable.add
  · exact (by fun_prop : Continuous (fun ω : Noise => ω (.inl ()) • timeMap)).measurable
  · exact Measurable.tsum fun n => (by unfold level; fun_prop : Continuous (level n)).measurable

theorem measurable_bridge : Measurable bridge := by
  unfold bridge
  exact measurable_wienerPath.sub
    (((ContinuousMap.measurable_eval oneTime).comp measurable_wienerPath).smul measurable_const)

theorem measurable_euclideanPaths (N : ℕ) (β : Duration) (X Y : Start N) :
    Measurable (euclideanPaths N β X Y) := by
  let F (b : Direction N → C(Time, ℝ)) : ContainerPath N :=
    ⟨fun t i => WithLp.toLp 2 (fun c => X i c + t.val*(Y i c-X i c) +
      Real.sqrt (2*β.val)*b (i,c) t), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Direction N → C(Time, ℝ)) × Time =>
      fun i => WithLp.toLp 2 (fun c => X i c + p.2.val*(Y i c-X i c) +
        Real.sqrt (2*β.val)*p.1 (i,c) p.2))
    fun_prop
  exact hF.measurable.comp
    (Measurable.of_eval fun d => measurable_bridge.comp (measurable_pi_apply d))

end SFLean.Full.Defs.Paths
