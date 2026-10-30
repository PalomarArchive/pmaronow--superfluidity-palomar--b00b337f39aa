module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FunProp
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto

@[expose] public section

/-! Definition companion of the independent comparison entry.
Gaussian-series construction: openai/math@1581d4cb, Apache-2.0. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Challenge.V2.Stiffness

namespace Paths
/-- Time convention: x_paper(s) = x_Challenge(s / beta), for 0 <= s <= beta.
The bridge keeps sqrt(2 * beta) and the generator-Delta heat density.
Paper coordinates W_1, W_2, W_3 are Lean coordinates 0, 1, 2. -/
abbrev Time := unitInterval
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev Length := {L : ℝ // 0 < L}
abbrev Duration := {β : ℝ // 0 < β}
abbrev Torus (L : Length) := Fin 3 → AddCircle L.val
abbrev Configuration (N : ℕ) (L : Length) := Fin N → Torus L
abbrev Start (N : ℕ) := Fin N → R3
abbrev Sector (N : ℕ) := Fin N → Fin 3 → ℤ
abbrev Direction (N : ℕ) := Fin N × Fin 3
abbrev PermCode (N : ℕ) := {σ : Fin N → Fin N // Function.Bijective σ}
abbrev ConfigurationPath (N : ℕ) (L : Length) := C(Time, Configuration N L)
abbrev ContainerPath (N : ℕ) := C(Time, Start N)
abbrev Sample (N : ℕ) (L : Length) := PermCode N × ConfigurationPath N L
abbrev ContainerSample (N : ℕ) := PermCode N × ContainerPath N
def zeroTime : Time := ⟨0, le_rfl, zero_le_one⟩
def oneTime : Time := ⟨1, zero_le_one, le_rfl⟩
def torusDistance (L : Length) (x y : Torus L) : ℝ :=
  Real.sqrt (∑ c : Fin 3, dist (x c) (y c) ^ 2)
def allowed (N : ℕ) (L : Length) (a : ℝ) : Set (Configuration N L) :=
  {X | ∀ i j : Fin N, i ≠ j → a < torusDistance L (X i) (X j)}
def dilatedContainer (Ω : Set R3) (L : Length) : Set R3 :=
  (fun x : R3 => L.val • x) '' Ω
def containerAllowed (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) : Set (Start N) :=
  {X | (∀ i, X i ∈ dilatedContainer Ω L) ∧
    ∀ i j : Fin N, i ≠ j → a < ‖X i - X j‖}
def project (L : Length) (x : R3) : Torus L := fun c => (x c : AddCircle L.val)
def projectConfiguration (N : ℕ) (L : Length) (X : Start N) : Configuration N L :=
  fun i => project L (X i)
def integerVector (k : Fin 3 → ℤ) : R3 := WithLp.toLp 2 (fun c => (k c : ℝ))
def translate (N : ℕ) (L : Length) (v : R3) (X : Configuration N L) : Configuration N L :=
  fun i c => X i c + (v c : AddCircle L.val)
def euclideanLebesgue : Measure R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.addHaar
def configurationLebesgue (N : ℕ) : Measure (Start N) :=
  Measure.pi (fun _ => euclideanLebesgue)
def fundamentalCube (N : ℕ) (L : Length) : Set (Start N) :=
  {X | ∀ i c, X i c ∈ Ico 0 L.val}
def startLaw (N : ℕ) (L : Length) : Measure (Start N) :=
  (configurationLebesgue N).restrict (fundamentalCube N L)
def torusLebesgue (N : ℕ) (L : Length) : Measure (Configuration N L) :=
  (startLaw N L).map (projectConfiguration N L)
def survives (N : ℕ) (L : Length) (a : ℝ) : Set (ConfigurationPath N L) :=
  {x | ∀ t : Time, x t ∈ allowed N L a}
def containerSurvives (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) : Set (ContainerPath N) :=
  {x | ∀ t : Time, x t ∈ containerAllowed N L a Ω}
def closedEndpoints (N : ℕ) (L : Length) (s : Sample N L) : Prop :=
  ∀ i, s.2 oneTime i = s.2 zeroTime (s.1.val i)
def containerClosedEndpoints (N : ℕ) (s : ContainerSample N) : Prop :=
  ∀ i, s.2 oneTime i = s.2 zeroTime (s.1.val i)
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
def torusBridge (N : ℕ) (L : Length) (β : Duration) (X Y : Start N) :
    Measure (ConfigurationPath N L) :=
  Measure.sum (fun k : Sector N =>
    (euclideanBridge N β X (liftedEndpoint N L Y k)).map (projectedPath N L))
def sectorLaw (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N))
    (k : Sector N) : Measure (Sample N L) :=
  (startLaw N L).bind (fun X =>
    (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
      (fun x => (⟨π, π.bijective⟩, projectedPath N L x)))
def rawBose (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : Measure (Sample N L) :=
  (N.factorial : ℝ≥0∞)⁻¹ •
    (Measure.sum (fun π : Equiv.Perm (Fin N) =>
      Measure.sum (fun k : Sector N => sectorLaw N L β π k))).restrict
        {s | s.2 ∈ survives N L a}
def partition (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : ℝ≥0∞ :=
  rawBose N L a β univ
def bose (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : Measure (Sample N L) :=
  (partition N L a β)⁻¹ • rawBose N L a β
def containerSectorLaw (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration)
    (π : Equiv.Perm (Fin N)) : Measure (ContainerSample N) :=
  ((configurationLebesgue N).restrict (containerAllowed N L a Ω)).bind (fun X =>
    (euclideanBridge N β X (fun i => X (π i))).map (fun x => (⟨π, π.bijective⟩, x)))
def rawContainerBose (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration) :
    Measure (ContainerSample N) :=
  (N.factorial : ℝ≥0∞)⁻¹ •
    (Measure.sum (fun π : Equiv.Perm (Fin N) => containerSectorLaw N L a Ω β π)).restrict
      {s | s.2 ∈ containerSurvives N L a Ω}
def containerPartition (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration) : ℝ≥0∞ :=
  rawContainerBose N L a Ω β univ
def containerBose (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration) :
    Measure (ContainerSample N) :=
  (containerPartition N L a Ω β)⁻¹ • rawContainerBose N L a Ω β
def representative (N : ℕ) (L : Length) (X : Configuration N L) : Start N :=
  fun i => WithLp.toLp 2 (fun c => (QuotientAddGroup.equivIcoMod L.property 0 (X i c)).val)
def killedKernel (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Configuration N L) : ℝ≥0∞ :=
  torusBridge N L β (representative N L X) (representative N L Y) (survives N L a)
def symmetrizedKernel (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Configuration N L) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ *
    ∑ π : Equiv.Perm (Fin N), killedKernel N L a β X (fun i => Y (π i))
def overlap (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (v : R3) : ℝ≥0∞ :=
  ∫⁻ X in allowed N L a, symmetrizedKernel N L a β X (translate N L (-v) X)
    ∂torusLebesgue N L
def isLift (L : Length) (x : C(Time, Torus L)) (z : C(Time, R3)) : Prop :=
  ∀ t c, (z t c : AddCircle L.val) = x t c
def liftedPath (L : Length) (x : C(Time, Torus L)) : C(Time, R3) :=
  Classical.epsilon (isLift L x)
def displacement (L : Length) (x : C(Time, Torus L)) : R3 :=
  liftedPath L x oneTime - liftedPath L x zeroTime
def particlePath (N : ℕ) (L : Length) (x : ConfigurationPath N L) (i : Fin N) :
    C(Time, Torus L) := ⟨fun t => x t i, by fun_prop⟩
def winding (N : ℕ) (L : Length) (s : Sample N L) : R3 :=
  L.val⁻¹ • ∑ i, displacement L (particlePath N L s.2 i)
def cross3 (v w : R3) : R3 := WithLp.toLp 2 (crossProduct v w)
def meshTime (m k : ℕ) : Time :=
  ⟨min 1 ((k : ℝ) / (2 : ℝ) ^ m),
    le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) (by positivity)), min_le_left _ _⟩
def singleLeftSum (m : ℕ) (x₀ : R3) (x : C(Time, R3)) : R3 :=
  (1/2 : ℝ) • ∑ k ∈ Finset.range (2 ^ m),
    cross3 (x (meshTime m k) - x₀) (x (meshTime m (k+1)) - x (meshTime m k))
def singleArea (x₀ : R3) (x : C(Time, R3)) : R3 := by
  classical
  exact if ∃ v, Tendsto (fun m => singleLeftSum m x₀ x) atTop (𝓝 v)
    then Classical.epsilon (fun v => Tendsto (fun m => singleLeftSum m x₀ x) atTop (𝓝 v))
    else 0
def containerParticlePath (N : ℕ) (x : ContainerPath N) (i : Fin N) : C(Time, R3) :=
  ⟨fun t => x t i, by fun_prop⟩
def area (N : ℕ) (x₀ : R3) (s : ContainerSample N) : R3 :=
  ∑ i, singleArea x₀ (containerParticlePath N s.2 i)
def directionalArea (N : ℕ) (x₀ n : R3) (s : ContainerSample N) : ℝ :=
  inner ℝ n (area N x₀ s)
def variance {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  ProbabilityTheory.variance f μ
def covariance {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → R3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ProbabilityTheory.covariance (fun x => f x i) (fun x => f x j) μ
def rayleigh (M : Matrix (Fin 3) (Fin 3) ℝ) (n : R3) : ℝ :=
  ∑ i, ∑ j, n i * M i j * n j
def lambdaMin (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  sInf {r | ∃ n : R3, ‖n‖ = 1 ∧ r = rayleigh M n}
end Paths

end SFLean.Full.Challenge.V2.Stiffness
