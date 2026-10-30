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

/-! Standalone statement entry. Gaussian construction: openai/math@1581d4cb, Apache-2.0.
The copied form and path definitions are compared in CorrespondenceSC modules. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Challenge.Stiffness.Paths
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
end SFLean.Full.Challenge.Stiffness.Paths
namespace SFLean.Full.Challenge.Stiffness.Operators
abbrev Length := {L : ℝ // 0 < L}
abbrev Temperature := {T : ℝ // 0 < T}
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev Direction (N : ℕ) := Fin N × Fin 3
abbrev Torus (L : Length) := Fin 3 → AddCircle L.val
abbrev Configuration (N : ℕ) (L : Length) := Fin N → Torus L
abbrev Lift (N : ℕ) := Fin N → Fin 3 → ℝ
abbrev Ambient (N : ℕ) := EuclideanSpace ℝ (Direction N)
def realLebesgue : Measure ℝ := (stdOrthonormalBasis ℝ ℝ).toBasis.addHaar
def circleLaw (L : Length) : Measure (AddCircle L.val) :=
  (realLebesgue.restrict (Ico 0 L.val)).map (fun x : ℝ => (x : AddCircle L.val))
def torusLaw (N : ℕ) (L : Length) : Measure (Configuration N L) :=
  Measure.pi (fun _ => Measure.pi (fun _ => circleLaw L))
def ambientLaw (N : ℕ) : Measure (Ambient N) :=
  (EuclideanSpace.basisFun (Direction N) ℝ).toBasis.addHaar
def torusDistance (L : Length) (x y : Torus L) : ℝ :=
  Real.sqrt (∑ c : Fin 3, dist (x c) (y c) ^ 2)
def torusAllowed (N : ℕ) (L : Length) (a : ℝ) : Set (Configuration N L) :=
  {X | ∀ i j, i ≠ j → a < torusDistance L (X i) (X j)}
def project (N : ℕ) (L : Length) (X : Lift N) : Configuration N L :=
  fun i c => (X i c : AddCircle L.val)
def representative (N : ℕ) (L : Length) (X : Configuration N L) : Lift N :=
  fun i c => (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (X i c)).val
def torusPermute {N : ℕ} {L : Length} (σ : Equiv.Perm (Fin N))
    (X : Configuration N L) : Configuration N L := fun i => X (σ i)
def position {N : ℕ} (X : Ambient N) (j : Fin N) : R3 :=
  WithLp.toLp 2 (fun c => X (j, c))
def ambientPermute {N : ℕ} (σ : Equiv.Perm (Fin N)) (X : Ambient N) : Ambient N :=
  WithLp.toLp 2 (fun p => X (σ p.1, p.2))
def dilate (L : Length) (Ω : Set R3) : Set R3 := (fun x : R3 => L.val • x) '' Ω
def containerAllowed (N : ℕ) (U : Set R3) (a : ℝ) : Set (Ambient N) :=
  {X | (∀ j, position X j ∈ U) ∧
    ∀ i j, i ≠ j → a < dist (position X i) (position X j)}
def cross3 (v w : R3) : R3 := WithLp.toLp 2 (crossProduct v w)
abbrev TorusL2 (N : ℕ) (L : Length) := Lp ℂ 2 (torusLaw N L)
abbrev ContainerL2 (N : ℕ) := Lp ℂ 2 (ambientLaw N)
def torusPhysical (N : ℕ) (L : Length) (a : ℝ) : Set (TorusL2 N L) :=
  {f | (∀ᵐ X ∂torusLaw N L, X ∉ torusAllowed N L a → f X = 0) ∧
    ∀ σ : Equiv.Perm (Fin N),
      (fun X => f (torusPermute σ X)) =ᵐ[torusLaw N L] f}
def containerPhysical (N : ℕ) (U : Set R3) (a : ℝ) : Set (ContainerL2 N) :=
  {f | (∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → f X = 0) ∧
    ∀ σ : Equiv.Perm (Fin N),
      (fun X => f (ambientPermute σ X)) =ᵐ[ambientLaw N] f}
abbrev FormJet (H : Type*) (ι : Type*) := PiLp 2 (fun _ : Option ι => H)
section Jet
variable {H ι : Type*}
def scalar (u : FormJet H ι) : H := u.ofLp none
def gradient (u : FormJet H ι) (p : ι) : H := u.ofLp (some p)
def makeJet (f : H) (g : ι → H) : FormJet H ι :=
  WithLp.toLp 2 (fun p => p.elim f g)
end Jet
abbrev TorusJet (N : ℕ) (L : Length) := FormJet (TorusL2 N L) (Direction N)
abbrev ContainerJet (N : ℕ) := FormJet (ContainerL2 N) (Direction N)
def torusDerivative (N : ℕ) (L : Length) (f : Configuration N L → ℂ)
    (p : Direction N) (X : Configuration N L) : ℂ :=
  fderiv ℝ (fun Y : Lift N => f (project N L Y)) (representative N L X)
    (Pi.single p.1 (Pi.single p.2 1))
def ambientDerivative (N : ℕ) (f : Ambient N → ℂ) (p : Direction N)
    (X : Ambient N) : ℂ := fderiv ℝ f X (EuclideanSpace.basisFun (Direction N) ℝ p)
def torusSmoothJets (N : ℕ) (L : Length) (a : ℝ) : Set (TorusJet N L) :=
  {u | ∃ f : Configuration N L → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lift N => f (project N L Y)) ∧
    HasCompactSupport f ∧ tsupport f ⊆ torusAllowed N L a ∧
    (∀ (σ : Equiv.Perm (Fin N)) X, f (torusPermute σ X) = f X) ∧
    ∃ hf : MemLp f 2 (torusLaw N L),
    ∃ hg : ∀ p, MemLp (torusDerivative N L f p) 2 (torusLaw N L),
      u = makeJet (hf.toLp f) (fun p => (hg p).toLp (torusDerivative N L f p))}
def containerSmoothJets (N : ℕ) (U : Set R3) (a : ℝ) : Set (ContainerJet N) :=
  {u | ∃ f : Ambient N → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
    tsupport f ⊆ containerAllowed N U a ∧
    (∀ (σ : Equiv.Perm (Fin N)) X, f (ambientPermute σ X) = f X) ∧
    ∃ hf : MemLp f 2 (ambientLaw N),
    ∃ hg : ∀ p, MemLp (ambientDerivative N f p) 2 (ambientLaw N),
      u = makeJet (hf.toLp f) (fun p => (hg p).toLp (ambientDerivative N f p))}
def torusFormDomain (N : ℕ) (L : Length) (a : ℝ) : Set (TorusJet N L) :=
  closure (torusSmoothJets N L a)
def containerFormDomain (N : ℕ) (U : Set R3) (a : ℝ) : Set (ContainerJet N) :=
  closure (containerSmoothJets N U a)
section AbstractForm
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]
abbrev physicalSpace (D : Set (FormJet H ι)) : Submodule ℂ H :=
  (Submodule.span ℂ (scalar '' D)).topologicalClosure
def kinetic (u : FormJet H ι) : ℝ := ∑ p, ‖gradient u p‖ ^ 2
def kineticPair (v u : FormJet H ι) : ℂ :=
  ∑ p, inner ℂ (gradient v p) (gradient u p)
end AbstractForm
def twisted {N : ℕ} {L : Length} (ϑ : R3) (u : TorusJet N L) : ℝ :=
  ∑ p : Direction N,
    ‖(-Complex.I) • gradient u p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar u‖ ^ 2
def axialTwist (θ : ℝ) : R3 := WithLp.toLp 2 (fun c => if c = 0 then θ else 0)
def angularIntegrand {N : ℕ} (n center : R3) (v u : ContainerJet N)
    (X : Ambient N) : ℂ :=
  star (scalar v X) * ∑ p : Direction N,
    ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) *
      (-Complex.I * gradient u p X)
def angularPair {N : ℕ} (n center : R3) (v u : ContainerJet N) : ℂ := by
  classical
  exact if Integrable (angularIntegrand n center v u) (ambientLaw N)
    then ∫ X, angularIntegrand n center v u X ∂ambientLaw N else 0
def rotating {N : ℕ} (n center : R3) (ω : ℝ) (u : ContainerJet N) : ℝ :=
  kinetic u - ω * (angularPair n center u u).re
section Minmax
variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]
def levelSup (s : J → H) (q : J → ℝ) (E : Submodule ℂ J) : EReal :=
  sSup {r | ∃ u : J, u ∈ E ∧ ‖s u‖ = 1 ∧ r = (q u : EReal)}
def minmax (s : J → H) (D : Set J) (q : J → ℝ) (k : ℕ) : EReal :=
  sInf {r | ∃ E : Submodule ℂ J, FiniteDimensional ℂ E ∧
    Module.finrank ℂ E = k + 1 ∧ (E : Set J) ⊆ D ∧ r = levelSup s q E}
def finiteLevels (s : J → H) (D : Set J) (q : J → ℝ) : Prop :=
  ∀ k, minmax s D q k ≠ ⊥ ∧ minmax s D q k ≠ ⊤
end Minmax
def heatWeight (t : ℝ) (e : EReal) : ℝ≥0∞ := by
  classical
  exact if e = ⊤ then 0 else if e = ⊥ then ⊤ else
    ENNReal.ofReal (Real.exp (-t * e.toReal))
section Heat
variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]
def heatSum (s : J → H) (D : Set J) (q : J → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, heatWeight t (minmax s D q k)
def partition (s : J → H) (D : Set J) (q : J → ℝ) (T : Temperature) : ℝ≥0∞ :=
  heatSum s D q T.val⁻¹
end Heat
def freeEnergy (T : Temperature) (Z : ℝ≥0∞) : ℝ := by
  classical
  exact if Z ≠ 0 ∧ Z ≠ ⊤ then -T.val * Real.log Z.toReal else 0
section Eigenfamilies
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]
def IsEigenfamily (D : Set (FormJet H ι))
    (b : FormJet H ι → FormJet H ι → ℂ) (eigenvalues : ℕ → ℝ)
    (u : ℕ → FormJet H ι) : Prop :=
  (∀ k, u k ∈ D) ∧ Orthonormal ℂ (fun k => scalar (u k)) ∧
  (Submodule.span ℂ (Set.range (fun k => scalar (u k)))).topologicalClosure =
    physicalSpace D ∧ Monotone eigenvalues ∧
  ∀ k v, v ∈ D → b v (u k) = (eigenvalues k : ℂ) * inner ℂ (scalar v) (scalar (u k))
def IsMinmaxEigenfamily (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ) (u : ℕ → FormJet H ι) : Prop :=
  finiteLevels scalar D q ∧
  IsEigenfamily D b (fun k => (minmax scalar D q k).toReal) u
def spectralJets (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ) : ℕ → FormJet H ι := by
  classical
  exact if h : ∃ u, IsMinmaxEigenfamily D q b u then Classical.choose h else fun _ => 0
def spectralWeight (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (T : Temperature) (k : ℕ) : ℝ :=
  Real.exp (-(minmax scalar D q k).toReal / T.val)
end Eigenfamilies
def torusPartition (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (ϑ : R3) : ℝ≥0∞ :=
  partition scalar (torusFormDomain N L a) (twisted ϑ) T
def torusFreeEnergyVector (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (ϑ : R3) : ℝ :=
  freeEnergy T (torusPartition N L a T ϑ)
def torusFreeEnergy (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (θ : ℝ) : ℝ :=
  torusFreeEnergyVector N L a T (axialTwist θ)
def superfluidFraction (N : ℕ) (_hN : 0 < N) (L : Length) (a : ℝ) (T : Temperature) : ℝ :=
  L.val ^ 2 / (2 * (N : ℝ)) * deriv (deriv (torusFreeEnergy N L a T)) 0
def containerPartition (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) (ω : ℝ) : ℝ≥0∞ :=
  partition scalar (containerFormDomain N U a) (rotating n center ω) T
def rotatingFreeEnergy (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) (ω : ℝ) : ℝ :=
  freeEnergy T (containerPartition N U a T n center ω)
def inertia (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature) (n center : R3) : ℝ :=
  -deriv (deriv (rotatingFreeEnergy N U a T n center)) 0
section Multipliers
variable {X : Type*} [MeasurableSpace X]
def multiplicationMoment (μ : Measure X) (b : X → ℝ) (ψ : Lp ℂ 2 μ) : ℝ := by
  classical
  let f := fun x => b x * ‖ψ x‖ ^ 2
  exact if Integrable f μ then ∫ x, f x ∂μ else 0
variable {ι : Type*} [Fintype ι]
def gibbsExpectation (μ : Measure X) (D : Set (FormJet (Lp ℂ 2 μ) ι))
    (q : FormJet (Lp ℂ 2 μ) ι → ℝ)
    (b : FormJet (Lp ℂ 2 μ) ι → FormJet (Lp ℂ 2 μ) ι → ℂ)
    (T : Temperature) (observable : X → ℝ) : ℝ := by
  classical
  let u := spectralJets D q b
  let w := spectralWeight D q T
  let Z := partition scalar D q T
  let terms := fun k => w k * multiplicationMoment μ observable (scalar (u k))
  exact if Z ≠ 0 ∧ Z ≠ ⊤ ∧ Summable terms then (∑' k, terms k) / Z.toReal else 0
end Multipliers
def radiusSquared {N : ℕ} (n center : R3) (X : Ambient N) : ℝ :=
  ∑ j : Fin N, ‖cross3 n (position X j - center)‖ ^ 2
def radiusObservable (N : ℕ) (U : Set R3) (a : ℝ) (n center : R3) : Ambient N → ℝ := by
  classical
  exact (containerAllowed N U a).indicator (radiusSquared n center)
def classicalInertia (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) : ℝ :=
  (1 / 2 : ℝ) * gibbsExpectation (ambientLaw N) (containerFormDomain N U a)
    kinetic kineticPair T (radiusObservable N U a n center)
def physicalRotatingFreeEnergy (N : ℕ) (Ω : Set R3) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) (ω : ℝ) : ℝ :=
  rotatingFreeEnergy N (dilate L Ω) a T n (L.val • x₀) ω
def physicalInertia (N : ℕ) (Ω : Set R3) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) : ℝ :=
  inertia N (dilate L Ω) a T n (L.val • x₀)
def physicalClassicalInertia (N : ℕ) (Ω : Set R3) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) : ℝ :=
  classicalInertia N (dilate L Ω) a T n (L.val • x₀)
def ncriFraction (N : ℕ) (Ω : Set R3) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) : ℝ := by
  classical
  let Icl := physicalClassicalInertia N Ω L a T n x₀
  exact if 0 < Icl then 1 - physicalInertia N Ω L a T n x₀ / Icl else 0
end SFLean.Full.Challenge.Stiffness.Operators
namespace SFLean.Full.Challenge.Stiffness.Thermal
open SFLean.Full.Challenge.Stiffness.Paths
open SFLean.Full.Challenge.Stiffness.Paths
structure Parameters where
  D : ℝ
  α : ℝ
  t : ℝ
  b : ℝ
  Creg : ℝ
  ell : ℝ
  theta : ℝ
  H : ℝ
def radius (p : Parameters) : ℝ := p.α / p.D
def closeScale (p : Parameters) : ℝ := p.b * p.D ^ (-(1/3) : ℝ)
def oscillationBound (p : Parameters) : ℝ := p.D ^ (1/12 : ℝ)
def endpointScale (p : Parameters) : ℝ := closeScale p / 8
def endpointDuration (p : Parameters) : ℝ := p.D⁻¹
def halfMesh (p : Parameters) : ℕ := ⌈p.t / radius p ^ 2⌉₊
def meshCount (p : Parameters) : ℕ := halfMesh p + halfMesh p
def meshDuration (p : Parameters) : ℝ := p.t / (halfMesh p : ℝ)
def clampTime (a : ℝ) : Time :=
  ⟨min 1 (max 0 a), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
def endpointTime (p : Parameters) : Time := clampTime (p.D⁻¹ / (2 * p.t))
def legEndpointTime (p : Parameters) : Time := clampTime (p.D⁻¹ / p.t)
def reverse (a : Time) : Time := ⟨1-a.val, by constructor <;> linarith [a.property.1, a.property.2]⟩
def interval (a b s : Time) : Time :=
  ⟨(1-s.val)*a.val+s.val*b.val, by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) a.property.1)
        (mul_nonneg s.property.1 b.property.1)
    · nlinarith [a.property.1, a.property.2, b.property.1, b.property.2,
        s.property.1, s.property.2]⟩
def meshTime {q : ℕ} (j : Fin q) (s : Time) : Time :=
  ⟨((j:ℝ)+s.val)/(q:ℝ), by
    have hq : (0:ℝ) < q := by exact_mod_cast j.pos
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) s.property.1) hq.le,
      (div_le_one hq).mpr ?_⟩
    have hj : (j:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast j.isLt
    linarith [s.property.2]⟩
def meshLift {q : ℕ} (j : Fin q) (z : C(Time, R3)) : C(Time, R3) :=
  ⟨fun s => z (meshTime j s), by unfold meshTime; fun_prop⟩
def euclideanDiameterMap (a b : Time) (z : C(Time, R3)) : C(Time × Time, ℝ) :=
  ⟨fun s => Real.sqrt (∑ c : Fin 3,
    (z (interval a b s.1) c - z (interval a b s.2) c)^2), by
      unfold interval
      fun_prop⟩
def euclideanDiameter (a b : Time) (z : C(Time, R3)) : ℝ :=
  ‖euclideanDiameterMap a b z‖
def liftedDiameter (L : Length) (a b : Time) (x : C(Time, Torus L)) : ℝ :=
  euclideanDiameter a b (liftedPath L x)
def regularLift (p : Parameters) (z : C(Time, R3)) : Prop :=
  (∀ j : Fin (meshCount p),
    euclideanDiameter zeroTime oneTime (meshLift j z) / radius p ≤ oscillationBound p) ∧
  ((meshCount p : ℝ)⁻¹ * ∑ j : Fin (meshCount p),
    (1 + euclideanDiameter zeroTime oneTime (meshLift j z) / radius p)^3 ≤ p.Creg) ∧
  euclideanDiameter zeroTime (endpointTime p) z ≤ endpointScale p ∧
  euclideanDiameter (reverse (endpointTime p)) oneTime z ≤ endpointScale p
def meshOscillation (L : Length) (p : Parameters) (x : C(Time, Torus L))
    (j : Fin (meshCount p)) : ℝ :=
  euclideanDiameter zeroTime oneTime (meshLift j (liftedPath L x)) / radius p
def regular (L : Length) (p : Parameters) (x : C(Time, Torus L)) : Prop :=
  (∀ j, meshOscillation L p x j ≤ oscillationBound p) ∧
  ((meshCount p : ℝ)⁻¹ * ∑ j, (1 + meshOscillation L p x j)^3 ≤ p.Creg) ∧
  liftedDiameter L zeroTime (endpointTime p) x ≤ endpointScale p ∧
  liftedDiameter L (reverse (endpointTime p)) oneTime x ≤ endpointScale p
def cellCenter {K : ℕ} (L : Length) (v : Fin 3 → Fin K) : Torus L :=
  fun c => ((v c : ℝ) : AddCircle L.val)
def cell (L : Length) (c : Torus L) : Set (Torus L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  exact {x | ∀ j, ((AddCircle.equivIco L.val (-L.val/2)) (x j-c j)).val ∈ Ico (-1/2:ℝ) (1/2)}
def starts {N : ℕ} (L : Length) (c : Torus L) (X : Configuration N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => X i ∈ cell L c)
def closeLabels {N : ℕ} (L : Length) (s : ℝ) (c : Torus L)
    (X : Configuration N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => torusDistance L (X i) c ≤ 5 ∧
    ∃ j : Fin N, j ≠ i ∧ torusDistance L (X i) (X j) ≤ s)
def visits {N : ℕ} (L : Length) (c : Torus L) (i : Fin N)
    (x : ConfigurationPath N L) : Prop := ∃ s : Time, torusDistance L (x s i) c ≤ 12
def visitors {N : ℕ} (L : Length) (c : Torus L)
    (x : ConfigurationPath N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => visits L c i x)
def longVisitors {N : ℕ} (L : Length) (c : Torus L)
    (x : ConfigurationPath N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => visits L c i x ∧
    1 < liftedDiameter L zeroTime oneTime (particlePath N L x i))
def certificate {N K : ℕ} (L : Length) (p : Parameters) (v : Fin 3 → Fin K)
    (x : ConfigurationPath N L) : Prop :=
  p.ell*p.D ≤ ((starts L (cellCenter L v) (x zeroTime)).card : ℝ) ∧
  ((closeLabels L (closeScale p) (cellCenter L v) (x zeroTime)).card : ℝ) < p.theta*p.D ∧
  ((closeLabels L (closeScale p) (cellCenter L v) (x oneTime)).card : ℝ) < p.theta*p.D ∧
  ((visitors L (cellCenter L v) x).card : ℝ) ≤ p.H*p.D ∧
  (∀ i, visits L (cellCenter L v) i x → regular L p (particlePath N L x i)) ∧
  ((longVisitors L (cellCenter L v) x).card : ℝ) < p.theta*p.D
open SFLean.Full.Challenge.Stiffness.Paths
def wienerSize (ω : Direction 1 → Noise) : ℝ := ∑ j : Fin 3, ‖wienerPath (ω (0,j))‖
def cubicWienerMean : ℝ :=
  ∫ ω, (1 + 12 * wienerSize ω)^3 ∂independentNoise 1
def meanCost : ℝ := (Real.exp 1 - 1) * cubicWienerMean
def regularityThreshold : ℝ := 64 * (meanCost + 1)
def SpatialConstants (α₀ ell theta b Creg : ℝ) : Prop :=
  2 ≤ α₀ ∧ 0 < ell ∧ ell ≤ 1 ∧ 0 < theta ∧ 3*theta < ell/2 ∧
  0 < b ∧ b < 1 ∧ regularityThreshold ≤ Creg
end SFLean.Full.Challenge.Stiffness.Thermal
namespace SFLean.Full.Challenge.Stiffness
open Paths
structure SpatialData where
  alpha0 : ℝ
  ell : ℝ
  theta : ℝ
  b : ℝ
  Creg : ℝ
def NumericalLocalConditions (s : SpatialData) : Prop :=
  Thermal.SpatialConstants s.alpha0 s.ell s.theta s.b s.Creg
def localParameters (s : SpatialData) (H D α t : ℝ) : Thermal.Parameters :=
  ⟨D, α, t, s.b, s.Creg, s.ell, s.theta, H⟩
def densityScale (alpha0 a ρ : ℝ) : ℝ :=
  alpha0 ^ (3/2 : ℝ) * (ρ*a^3) ^ (-(1/2) : ℝ)
def temperatureThreshold (alpha0 a ρ : ℝ) : ℝ :=
  ρ*a / (16 * Real.log (densityScale alpha0 a ρ))
def betaOf (T : Operators.Temperature) : Duration := ⟨T.val⁻¹, inv_pos.mpr T.property⟩
def integerLength (K : ℕ) (hK : 0 < K) : Length := ⟨K, by exact_mod_cast hK⟩
def twice (t : Duration) : Duration := ⟨2*t.val, by linarith [t.property]⟩
def remainderTime (β t : Duration) (h : 2*t.val < β.val) : Duration :=
  ⟨β.val-2*t.val, sub_pos.mpr h⟩
/-- The path marginal of (8.3), including the symmetric complementary-time kernel. -/
def torusSlab (N : ℕ) (L : Length) (a : ℝ) (β t : Duration)
    (h : 2*t.val < β.val) : Measure (ConfigurationPath N L) :=
  (Paths.partition N L a β)⁻¹ • (torusLebesgue N L).bind (fun X =>
    (torusLebesgue N L).bind (fun Y =>
      symmetrizedKernel N L a (remainderTime β t h) Y X •
        (torusBridge N L (twice t) (Paths.representative N L X)
          (Paths.representative N L Y)).restrict (survives N L a)))
def containerKernel (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration)
    (X Y : Start N) : ℝ≥0∞ :=
  euclideanBridge N β X Y (containerSurvives N L a Ω)
def containerSymmetricKernel (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration)
    (X Y : Start N) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin N),
    containerKernel N L a Ω β X (fun i => Y (π i))
def containerSlab (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β t : Duration)
    (h : 2*t.val < β.val) : Measure (ContainerPath N) :=
  (Paths.containerPartition N L a Ω β)⁻¹ • (configurationLebesgue N).bind (fun X =>
    (configurationLebesgue N).bind (fun Y =>
      containerSymmetricKernel N L a Ω (remainderTime β t h) Y X •
        (euclideanBridge N (twice t) X Y).restrict (containerSurvives N L a Ω)))
def LiminfGe (u : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ b < c, ∀ᶠ k in atTop, b < u k
def shapeMass (Ω : Set R3) : ℝ≥0∞ := euclideanLebesgue Ω
def shapeVolume (Ω : Set R3) : ℝ := (shapeMass Ω).toReal
def BulkCutoff (Ω : Set R3) (g : R3 → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
  (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ Integrable (fun x => g x ^ 2) euclideanLebesgue ∧
  Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2) euclideanLebesgue ∧
  0 < ∫ x, g x ^ 2 ∂euclideanLebesgue ∧
  shapeVolume Ω / 2 ≤ ∫ x, g x ^ 2 ∂euclideanLebesgue
def cutoffEnergy (g : R3 → ℝ) : ℝ :=
  (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂euclideanLebesgue) /
    (∫ x, g x ^ 2 ∂euclideanLebesgue)
/-- Infimum over ordinary smooth bulk cutoffs, with one unit of slack. -/
def shapeScale (Ω : Set R3) : ℝ :=
  max 1 (max (shapeVolume Ω ^ (-(1/3) : ℝ))
    (Real.sqrt (sInf {e | ∃ g, BulkCutoff Ω g ∧ e = cutoffEnergy g} + 1)))
def interior (Ω : Set R3) (L : Length) (v : Fin 3 → ℤ) : Prop :=
  integerVector v ∈ dilatedContainer Ω L ∧
    ∀ y, y ∉ dilatedContainer Ω L → 64 ≤ dist (integerVector v) y
def containerCell (v : Fin 3 → ℤ) : Set R3 :=
  {x | ∀ c, x c - (v c : ℝ) ∈ Ico (-1/2 : ℝ) (1/2)}
def containerStarts {N : ℕ} (v : Fin 3 → ℤ) (X : Start N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => X i ∈ containerCell v)
def containerClose {N : ℕ} (s0 : ℝ) (v : Fin 3 → ℤ) (X : Start N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => dist (X i) (integerVector v) ≤ 5 ∧
    ∃ j, j ≠ i ∧ dist (X i) (X j) ≤ s0)
def containerVisits {N : ℕ} (v : Fin 3 → ℤ) (x : ContainerPath N) (i : Fin N) : Prop :=
  ∃ s : Time, dist (x s i) (integerVector v) ≤ 12
def containerVisitors {N : ℕ} (v : Fin 3 → ℤ) (x : ContainerPath N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (containerVisits v x)
def containerLongVisitors {N : ℕ} (v : Fin 3 → ℤ) (x : ContainerPath N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => containerVisits v x i ∧
    1 < Thermal.euclideanDiameter zeroTime oneTime (containerParticlePath N x i))
/-- The six tests, with Euclidean diameters and closed radius-12 visits. -/
def containerCertificate {N : ℕ} (p : Thermal.Parameters) (v : Fin 3 → ℤ)
    (x : ContainerPath N) : Prop :=
  p.ell*p.D ≤ ((containerStarts v (x zeroTime)).card : ℝ) ∧
  ((containerClose (Thermal.closeScale p) v (x zeroTime)).card : ℝ) < p.theta*p.D ∧
  ((containerClose (Thermal.closeScale p) v (x oneTime)).card : ℝ) < p.theta*p.D ∧
  ((containerVisitors v x).card : ℝ) ≤ p.H*p.D ∧
  (∀ i, containerVisits v x i → Thermal.regularLift p (containerParticlePath N x i)) ∧
  ((containerLongVisitors v x).card : ℝ) < p.theta*p.D
def TorusJointAt (s : SpatialData) (p H : ℝ) (t : Duration) (D0 : ℝ) : Prop :=
  ∀ (K : ℕ) (hK : 0 < K), 100 ≤ K → ∀ N : ℕ, 0 < N →
    let D := (N : ℝ)/(K : ℝ)^3
    ∀ α : ℝ, s.alpha0/2 ≤ α → α ≤ 2*s.alpha0 →
    ∀ T : Operators.Temperature, T.val ≤ (s.alpha0/16)/Real.log D →
    D0 ≤ D → ∀ h : 2*t.val < T.val⁻¹, ∀ A : Finset (Fin 3 → Fin K),
      torusSlab N (integerLength K hK) (α/D) (betaOf T) t h
        {x | ∀ v ∈ A, ¬Thermal.certificate (integerLength K hK)
          (localParameters s H D α t.val) v x} ≤ ENNReal.ofReal (p ^ A.card)
def ContainerJointAt (s : SpatialData) (p H : ℝ) (t : Duration) (D0 : ℝ) : Prop :=
  ∀ Ω : Set R3, IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω →
    ∀ (K : ℕ) (hK : 0 < K), shapeScale Ω ≤ (K : ℝ) → ∀ N : ℕ, 0 < N →
    let D := (N : ℝ)/((K : ℝ)^3*shapeVolume Ω)
    ∀ α : ℝ, s.alpha0/2 ≤ α → α ≤ 2*s.alpha0 →
    ∀ T : Operators.Temperature, T.val ≤ (s.alpha0/16)/Real.log D →
    D0 ≤ D → ∀ h : 2*t.val < T.val⁻¹, ∀ A : Finset (Fin 3 → ℤ),
      (∀ v ∈ A, interior Ω (integerLength K hK) v) →
      containerSlab N (integerLength K hK) (α/D) Ω (betaOf T) t h
        {x | ∀ v ∈ A, ¬containerCertificate (localParameters s H D α t.val) v x} ≤
          ENNReal.ofReal (p ^ A.card)
def TorusJointSupply (s : SpatialData) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ H : ℝ, 0 < H ∧ ∃ tbar : ℝ, 0 < tbar ∧ tbar ≤ 1 ∧
    ∀ t : Duration, t.val ≤ tbar → ∃ D0 : ℝ, 2 < D0 ∧ TorusJointAt s p H t D0
def ContainerJointSupply (s : SpatialData) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ H : ℝ, 0 < H ∧ ∃ tbar : ℝ, 0 < tbar ∧ tbar ≤ 1 ∧
    ∀ t : Duration, t.val ≤ tbar → ∃ D0 : ℝ, 2 < D0 ∧ ContainerJointAt s p H t D0
def CommonThermalSupplyStatement : Prop :=
  ∃ s : SpatialData, NumericalLocalConditions s ∧ TorusJointSupply s ∧ ContainerJointSupply s
def fluid (N : ℕ) (L : Length) (a : ℝ) (T : Operators.Temperature) : ℝ :=
  L.val^2 / (2*(N : ℝ)) * deriv (deriv (Operators.torusFreeEnergy N L a T)) 0
def TorusMeaning (N : ℕ) (L : Length) (a : ℝ) (T : Operators.Temperature) : Prop :=
  0 < N ∧ (allowed N L a).Nonempty ∧
  0 < Paths.partition N L a (betaOf T) ∧ Paths.partition N L a (betaOf T) ≠ ⊤ ∧
  IsProbabilityMeasure (bose N L a (betaOf T)) ∧
  MemLp (winding N L) 2 (bose N L a (betaOf T)) ∧
  (∀ θ, 0 < Operators.torusPartition N L a T (Operators.axialTwist θ) ∧
    Operators.torusPartition N L a T (Operators.axialTwist θ) ≠ ⊤) ∧
  ContDiff ℝ 2 (Operators.torusFreeEnergy N L a T)
def StiffnessAsymptoticStatement (alpha0 c0 c1 : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ*a^3 ≤ c0 →
    ∀ T : Operators.Temperature, T.val < temperatureThreshold alpha0 a ρ →
    ∀ (N : ℕ → ℕ) (L : ℕ → Length), (∀ k, 0 < N k) →
      Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
      Tendsto (fun k => (N k : ℝ)/(L k).val^3) atTop (𝓝 ρ) →
      (∀ᶠ k in atTop, TorusMeaning (N k) (L k) a T) ∧
      LiminfGe (fun k => fluid (N k) (L k) a T) (c1*(ρ*a^3)^(3/8 : ℝ))
/-- One size threshold precedes L, N and the whole closed temperature interval. -/
def StiffnessUniformStatement (alpha0 c0 c1 : ℝ) : Prop :=
  ∀ a ρ1 ρ2 : ℝ, 0 < a → 0 < ρ1 → ρ1 ≤ ρ2 → ρ2*a^3 ≤ 2*c0 →
    ∃ L0 : ℝ, 0 < L0 ∧ ∀ L : Length, L0 ≤ L.val → ∀ N : ℕ, 0 < N →
      let ρL := (N : ℝ)/L.val^3
      ρ1 ≤ ρL → ρL ≤ ρ2 → ∀ T : Operators.Temperature,
      T.val ≤ temperatureThreshold alpha0 a ρL →
      TorusMeaning N L a T ∧ c1*(ρL*a^3)^(3/8 : ℝ) ≤ fluid N L a T
def scaledWinding (N : ℕ) (L : Length) (T : Operators.Temperature) (ρ : ℝ)
    (x : Sample N L) : R3 := (Real.sqrt (T.val⁻¹*ρ*L.val))⁻¹ • winding N L x
def scaledWindingLaw (N : ℕ) (L : Length) (a : ℝ) (T : Operators.Temperature)
    (ρ : ℝ) : Measure R3 := (bose N L a (betaOf T)).map (scaledWinding N L T ρ)
/-- Upper clauses retain the wider scope, without a size-limit condition. -/
def ScaledMGFStatement : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ∀ T : Operators.Temperature,
    ∀ (N : ℕ) (L : Length), 0 < N → (allowed N L a).Nonempty → ∀ u : R3,
      Integrable (fun x => Real.exp (inner ℝ u (scaledWinding N L T ρ x)))
        (bose N L a (betaOf T)) ∧
      (∫ x, Real.exp (inner ℝ u (scaledWinding N L T ρ x)) ∂bose N L a (betaOf T)) ≤
        Real.exp ((N : ℝ)*‖u‖^2/(ρ*L.val^3))
def UniformWindingMomentsStatement : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ∀ T : Operators.Temperature,
    ∀ (N : ℕ → ℕ) (L : ℕ → Length), (∀ k, 0 < N k) →
      (∀ k, (allowed (N k) (L k) a).Nonempty) →
      Tendsto (fun k => (N k : ℝ)/(L k).val^3) atTop (𝓝 ρ) →
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
        Integrable (fun x => ‖scaledWinding (N k) (L k) T ρ x‖^p)
          (bose (N k) (L k) a (betaOf T)) ∧
        (∫ x, ‖scaledWinding (N k) (L k) T ρ x‖^p ∂bose (N k) (L k) a (betaOf T)) ≤ C
/-- Weak convergence against all bounded continuous real test functions. -/
def WeakConverges (μ : ℕ → Measure R3) (ν : Measure R3) : Prop :=
  ∀ f : BoundedContinuousFunction R3 ℝ,
    (∀ k, Integrable f (μ k)) ∧ Integrable f ν ∧
    Tendsto (fun k => ∫ x, f x ∂μ k) atTop (𝓝 (∫ x, f x ∂ν))
def WindingLimitStatement (alpha0 c0 c1 : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ*a^3 ≤ c0 →
    ∀ T : Operators.Temperature, T.val < temperatureThreshold alpha0 a ρ →
    ∀ (N : ℕ → ℕ) (L : ℕ → Length), (∀ k, 0 < N k) →
      Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
      Tendsto (fun k => (N k : ℝ)/(L k).val^3) atTop (𝓝 ρ) →
      ∀ j : ℕ → ℕ, StrictMono j → ∀ ν : Measure R3, IsProbabilityMeasure ν →
        WeakConverges (fun k => scaledWindingLaw (N (j k)) (L (j k)) a T ρ) ν →
        Integrable (fun x : R3 => x) ν ∧ MemLp (fun x : R3 => x) 2 ν ∧
        (∫ x : R3, x ∂ν) = 0 ∧ ∀ u : R3,
          2*c1*(ρ*a^3)^(3/8 : ℝ)*‖u‖^2 ≤ rayleigh (covariance ν (fun x => x)) u ∧
          rayleigh (covariance ν (fun x => x)) u ≤ 2*‖u‖^2
def StiffnessPackageStatement (alpha0 : ℝ) : Prop :=
  ∃ c0 c1 : ℝ, 0 < c0 ∧ 0 < c1 ∧ 2*c0 < alpha0^3 ∧
    StiffnessAsymptoticStatement alpha0 c0 c1 ∧ StiffnessUniformStatement alpha0 c0 c1 ∧
    ScaledMGFStatement ∧ UniformWindingMomentsStatement ∧ WindingLimitStatement alpha0 c0 c1
def StiffnessChallengeStatement : Prop :=
  ∀ s : SpatialData, NumericalLocalConditions s → TorusJointSupply s →
    StiffnessPackageStatement s.alpha0
def TorusThermalSupplyStatement : Prop :=
  ∃ s : SpatialData, NumericalLocalConditions s ∧ TorusJointSupply s
def StiffnessCheckpointStatement : Prop :=
  TorusThermalSupplyStatement → ∃ alpha0 : ℝ, 2 ≤ alpha0 ∧ StiffnessPackageStatement alpha0
end SFLean.Full.Challenge.Stiffness
