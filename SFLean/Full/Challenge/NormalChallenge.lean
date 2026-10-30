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
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section

/-! Independent Mathlib statement entry: Normal.
Gaussian series originate in openai/math@1581d4cb,
OAI/Analysis/HardSphere/Bridges/Index.lean (Apache-2.0).
The physical claims below are transparent propositions. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Challenge.Normal

namespace Paths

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

def zeroTime : Time := ⟨0, le_rfl, zero_le_one⟩

def oneTime : Time := ⟨1, zero_le_one, le_rfl⟩

def torusDistance (L : Length) (x y : Torus L) : ℝ :=
  Real.sqrt (∑ c : Fin 3, dist (x c) (y c) ^ 2)

def allowed (N : ℕ) (L : Length) (a : ℝ) : Set (Configuration N L) :=
  {X | ∀ i j : Fin N, i ≠ j → a < torusDistance L (X i) (X j)}

def project (L : Length) (x : R3) : Torus L := fun c => (x c : AddCircle L.val)

def projectConfiguration (N : ℕ) (L : Length) (X : Start N) : Configuration N L :=
  fun i => project L (X i)

def integerVector (k : Fin 3 → ℤ) : R3 := WithLp.toLp 2 (fun c => (k c : ℝ))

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

def bridge (ω : Noise) : C(Time, ℝ) :=
  wienerPath ω - wienerPath ω oneTime • timeMap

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

def isLift (L : Length) (x : C(Time, Torus L)) (z : C(Time, R3)) : Prop :=
  ∀ t c, (z t c : AddCircle L.val) = x t c

def liftedPath (L : Length) (x : C(Time, Torus L)) : C(Time, R3) :=
  Classical.epsilon (isLift L x)

def displacement (L : Length) (x : C(Time, Torus L)) : R3 :=
  liftedPath L x oneTime - liftedPath L x zeroTime

def particlePath (N : ℕ) (L : Length) (x : ConfigurationPath N L) (i : Fin N) :
    C(Time, Torus L) := ⟨fun t => x t i, by fun_prop⟩
/-- W is defined on the paper's path space, independently of sector labels. -/

def winding (N : ℕ) (L : Length) (s : Sample N L) : R3 :=
  L.val⁻¹ • ∑ i, displacement L (particlePath N L s.2 i)

def variance {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  ProbabilityTheory.variance f μ

def covariance {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → R3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ProbabilityTheory.covariance (fun x => f x i) (fun x => f x j) μ

def rayleigh (M : Matrix (Fin 3) (Fin 3) ℝ) (n : R3) : ℝ :=
  ∑ i, ∑ j, n i * M i j * n j

end Paths

namespace Operators

abbrev Length := {L : ℝ // 0 < L}

abbrev Temperature := {T : ℝ // 0 < T}

abbrev R3 := EuclideanSpace ℝ (Fin 3)

abbrev Direction (N : ℕ) := Fin N × Fin 3

abbrev Torus (L : Length) := Fin 3 → AddCircle L.val

abbrev Configuration (N : ℕ) (L : Length) := Fin N → Torus L

abbrev Lift (N : ℕ) := Fin N → Fin 3 → ℝ

def realLebesgue : Measure ℝ := (stdOrthonormalBasis ℝ ℝ).toBasis.addHaar

def circleLaw (L : Length) : Measure (AddCircle L.val) :=
  (realLebesgue.restrict (Ico 0 L.val)).map (fun x : ℝ => (x : AddCircle L.val))

def torusLaw (N : ℕ) (L : Length) : Measure (Configuration N L) :=
  Measure.pi (fun _ => Measure.pi (fun _ => circleLaw L))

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

abbrev TorusL2 (N : ℕ) (L : Length) := Lp ℂ 2 (torusLaw N L)

def torusPhysical (N : ℕ) (L : Length) (a : ℝ) : Set (TorusL2 N L) :=
  {f | (∀ᵐ X ∂torusLaw N L, X ∉ torusAllowed N L a → f X = 0) ∧
    ∀ σ : Equiv.Perm (Fin N),
      (fun X => f (torusPermute σ X)) =ᵐ[torusLaw N L] f}

abbrev FormJet (H : Type*) (ι : Type*) := PiLp 2 (fun _ : Option ι => H)

section Jet
variable {H ι : Type*}

def scalar (u : FormJet H ι) : H := u.ofLp none

def gradient (u : FormJet H ι) (p : ι) : H := u.ofLp (some p)

def makeJet (f : H) (g : ι → H) : FormJet H ι :=
  WithLp.toLp 2 (fun p => p.elim f g)

end Jet

abbrev TorusJet (N : ℕ) (L : Length) := FormJet (TorusL2 N L) (Direction N)

def torusDerivative (N : ℕ) (L : Length) (f : Configuration N L → ℂ)
    (p : Direction N) (X : Configuration N L) : ℂ :=
  fderiv ℝ (fun Y : Lift N => f (project N L Y)) (representative N L X)
    (Pi.single p.1 (Pi.single p.2 1))

def torusSmoothJets (N : ℕ) (L : Length) (a : ℝ) : Set (TorusJet N L) :=
  {u | ∃ f : Configuration N L → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lift N => f (project N L Y)) ∧
    HasCompactSupport f ∧ tsupport f ⊆ torusAllowed N L a ∧
    (∀ (σ : Equiv.Perm (Fin N)) X, f (torusPermute σ X) = f X) ∧
    ∃ hf : MemLp f 2 (torusLaw N L),
    ∃ hg : ∀ p, MemLp (torusDerivative N L f p) 2 (torusLaw N L),
      u = makeJet (hf.toLp f) (fun p => (hg p).toLp (torusDerivative N L f p))}

def torusFormDomain (N : ℕ) (L : Length) (a : ℝ) : Set (TorusJet N L) :=
  closure (torusSmoothJets N L a)

section AbstractForm
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

abbrev physicalSpace (D : Set (FormJet H ι)) : Submodule ℂ H :=
  (Submodule.span ℂ (scalar '' D)).topologicalClosure

def kinetic (u : FormJet H ι) : ℝ := ∑ p, ‖gradient u p‖ ^ 2

def kineticPair (v u : FormJet H ι) : ℂ :=
  ∑ p, inner ℂ (gradient v p) (gradient u p)

def weakGraph (D : Set (FormJet H ι)) (q : FormJet H ι → FormJet H ι → ℂ) :
    Set (physicalSpace D × physicalSpace D) :=
  {z | ∃ u ∈ D, scalar u = (z.1 : H) ∧
    ∀ v ∈ D, q v u = inner ℂ (scalar v) (z.2 : H)}

def IsClosedForm (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ) : Prop :=
  IsClosed D ∧ (∃ Q : Submodule ℂ (FormJet H ι), (Q : Set _) = D) ∧
  Set.InjOn scalar D ∧ ∃ c A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ u ∈ D,
    0 ≤ q u + c * ‖scalar u‖ ^ 2 ∧
    ‖u‖ ^ 2 ≤ A * (q u + c * ‖scalar u‖ ^ 2) ∧
    q u + c * ‖scalar u‖ ^ 2 ≤ B * ‖u‖ ^ 2

def HasSelfAdjointOperator (D : Set (FormJet H ι))
    (q : FormJet H ι → FormJet H ι → ℂ) : Prop :=
  ∃ A : physicalSpace D →ₗ.[ℂ] physicalSpace D,
    IsSelfAdjoint A ∧ (A.graph : Set _) = weakGraph D q

def HasCompactResolvent (D : Set (FormJet H ι))
    (q : FormJet H ι → FormJet H ι → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ R : physicalSpace D →L[ℂ] physicalSpace D,
    IsCompactOperator R ∧ ∀ f : physicalSpace D, ∃ u ∈ D,
      scalar u = (R f : H) ∧ ∀ v ∈ D,
        q v u + (c : ℂ) * inner ℂ (scalar v) (scalar u) =
          inner ℂ (scalar v) (f : H)

end AbstractForm

def twistedPair {N : ℕ} {L : Length} (ϑ : R3) (v u : TorusJet N L) : ℂ :=
  ∑ p : Direction N, inner ℂ
    ((-Complex.I) • gradient v p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar v)
    ((-Complex.I) • gradient u p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar u)

def twisted {N : ℕ} {L : Length} (ϑ : R3) (u : TorusJet N L) : ℝ :=
  ∑ p : Direction N,
    ‖(-Complex.I) • gradient u p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar u‖ ^ 2

def axialTwist (θ : ℝ) : R3 := WithLp.toLp 2 (fun c => if c = 0 then θ else 0)

def torusHamiltonianGraph (N : ℕ) (L : Length) (a : ℝ) (ϑ : R3) :=
  weakGraph (torusFormDomain N L a) (twistedPair ϑ)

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

end Eigenfamilies

def torusPartition (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (ϑ : R3) : ℝ≥0∞ :=
  partition scalar (torusFormDomain N L a) (twisted ϑ) T

def torusFreeEnergyVector (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (ϑ : R3) : ℝ :=
  freeEnergy T (torusPartition N L a T ϑ)

def torusFreeEnergy (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (θ : ℝ) : ℝ :=
  torusFreeEnergyVector N L a T (axialTwist θ)

def superfluidFraction (N : ℕ) (_hN : 0 < N) (L : Length) (a : ℝ) (T : Temperature) : ℝ :=
  L.val ^ 2 / (2 * (N : ℝ)) * deriv (deriv (torusFreeEnergy N L a T)) 0

end Operators


/-- Positive inverse temperature, β = 1/T. -/
def duration (T : Operators.Temperature) : Paths.Duration :=
  ⟨T.val⁻¹, inv_pos.mpr T.property⟩

/-- The high-temperature endpoint in Theorem 1.5 (`thm:main-normal`). -/
def highTemperature (ε ρ : ℝ) : ℝ :=
  (1 + ε) * 4 * Real.pi * Real.rpow ρ (2 / 3 : ℝ)

/-- The exact 57 response bound, equation (`eq:intro-normal`), P:598–600. -/
def responseBound (ε L T : ℝ) : ℝ :=
  57 * Real.rpow (L ^ 2 * T / (4 * Real.pi)) (3 / 4 : ℝ) *
    Real.exp (-(L / 4) * Real.sqrt (T * Real.log (1 + ε)))

/-- The exact 190 winding-event bound, P:601. -/
def windingProbabilityBound (ε L T : ℝ) : ℝ :=
  190 * Real.rpow (L ^ 2 * T / (4 * Real.pi)) (3 / 2 : ℝ) *
    Real.exp (-(L / 2) * Real.sqrt (T * Real.log (1 + ε)))

/-- First winding coordinate, with the convention 0 : Fin 3 for the paper's W₁. -/
def firstWinding (N : ℕ) (L : Paths.Length) (s : Paths.Sample N L) : ℝ :=
  Paths.winding N L s 0

/-- Analytic construction obligations are conclusions, with physical premises only. -/
def OperatorSemanticsStatement : Prop :=
  ∀ (N : ℕ) (L : Operators.Length) (a : ℝ) (T : Operators.Temperature),
    0 < N → 0 < a → (Operators.torusAllowed N L a).Nonempty →
    Operators.torusLaw N L = Paths.torusLebesgue N L ∧
    (Operators.physicalSpace (Operators.torusFormDomain N L a) : Set (Operators.TorusL2 N L)) =
      Operators.torusPhysical N L a ∧
    ∀ ϑ : Operators.R3,
      Operators.IsClosedForm (Operators.torusFormDomain N L a) (Operators.twisted ϑ) ∧
      Operators.HasSelfAdjointOperator (Operators.torusFormDomain N L a)
        (Operators.twistedPair ϑ) ∧
      Operators.HasCompactResolvent (Operators.torusFormDomain N L a)
        (Operators.twistedPair ϑ) ∧
      Operators.finiteLevels Operators.scalar (Operators.torusFormDomain N L a)
        (Operators.twisted ϑ) ∧
      (∃ u, Operators.IsMinmaxEigenfamily (Operators.torusFormDomain N L a)
        (Operators.twisted ϑ) (Operators.twistedPair ϑ) u) ∧
      0 < Operators.torusPartition N L a T ϑ ∧ Operators.torusPartition N L a T ϑ ≠ ⊤

/-- C² free energy, path normalization, heat-mass equality and PC identity,
(`lem:id-blocks`, `prop:id-winding`), P:1436–1506. No analytic premise is taken. -/
def ResponseRegularityStatement : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (L : Operators.Length) (a : ℝ)
    (T : Operators.Temperature), 0 < a → (Operators.torusAllowed N L a).Nonempty →
    let β := duration T
    let μ := Paths.bose N L a β
    0 < Paths.partition N L a β ∧ Paths.partition N L a β ≠ ⊤ ∧
    IsProbabilityMeasure μ ∧ Measurable (Paths.winding N L) ∧
    MemLp (Paths.winding N L) 2 μ ∧ MemLp (firstWinding N L) 2 μ ∧
    Integrable (Paths.winding N L) μ ∧
    ContDiff ℝ 2 (Operators.torusFreeEnergy N L a T) ∧
    Operators.torusPartition N L a T 0 = Paths.partition N L a β ∧
    deriv (deriv (Operators.torusFreeEnergy N L a T)) 0 =
      T.val * Paths.variance μ (firstWinding N L) ∧
    Operators.superfluidFraction N hN L a T =
      T.val * L.val ^ 2 / (2 * (N : ℝ)) * Paths.variance μ (firstWinding N L) ∧
    0 ≤ Operators.superfluidFraction N hN L a T ∧
    Operators.superfluidFraction N hN L a T ≤ 1

/-- Theorem 1.5 finite bounds. The one size threshold precedes every T in the
unbounded high-temperature interval. Finite sequence prefixes may be infeasible. -/
def ThmMainNormalFiniteStatement : Prop :=
  ∀ (ε a ρ : ℝ), 0 < ε → ε ≤ 1 → 0 < a → 0 < ρ →
    ρ * a ^ 3 ≤ (ε / 100) ^ 3 → ∀ (N : ℕ → ℕ) (L : ℕ → Operators.Length),
    Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ k : ℕ, L₀ ≤ (L k).val →
      0 < N k ∧ (Operators.torusAllowed (N k) (L k) a).Nonempty ∧
      ∀ T : Operators.Temperature, highTemperature ε ρ ≤ T.val →
        (∀ hN : 0 < N k, Operators.superfluidFraction (N k) hN (L k) a T ≤
          responseBound ε (L k).val T.val) ∧
        Paths.bose (N k) (L k) a (duration T) {s | Paths.winding (N k) (L k) s ≠ 0} ≤
          ENNReal.ofReal (windingProbabilityBound ε (L k).val T.val)

/-- Theorem 1.5: f_s tends to zero uniformly for every T ≥ T_hi. -/
def ThmMainNormalUniformResponseStatement : Prop :=
  ∀ (ε a ρ : ℝ), 0 < ε → ε ≤ 1 → 0 < a → 0 < ρ →
    ρ * a ^ 3 ≤ (ε / 100) ^ 3 → ∀ (N : ℕ → ℕ) (L : ℕ → Operators.Length),
    Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ k : ℕ, L₀ ≤ (L k).val →
      0 < N k ∧ ∀ T : Operators.Temperature, highTemperature ε ρ ≤ T.val →
        ∀ hN : 0 < N k, |Operators.superfluidFraction (N k) hN (L k) a T| < δ

/-- Theorem 1.5: Var(W₁) tends to zero uniformly on the same unbounded interval. -/
def ThmMainNormalUniformVarianceStatement : Prop :=
  ∀ (ε a ρ : ℝ), 0 < ε → ε ≤ 1 → 0 < a → 0 < ρ →
    ρ * a ^ 3 ≤ (ε / 100) ^ 3 → ∀ (N : ℕ → ℕ) (L : ℕ → Operators.Length),
    Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ k : ℕ, L₀ ≤ (L k).val →
      ∀ T : Operators.Temperature, highTemperature ε ρ ≤ T.val →
        MemLp (firstWinding (N k) (L k)) 2 (Paths.bose (N k) (L k) a (duration T)) ∧
        |Paths.variance (Paths.bose (N k) (L k) a (duration T))
          (firstWinding (N k) (L k))| < δ

/-- Theorem 1.5 (`thm:main-normal`), all finite and uniform clauses, P:596–601. -/
def ThmMainNormalStatement : Prop :=
  ThmMainNormalFiniteStatement ∧ ThmMainNormalUniformResponseStatement ∧
    ThmMainNormalUniformVarianceStatement

/-- Entry 2: concrete operator semantics, regularity/PC and the full normal theorem. -/
def NormalChallengeStatement : Prop :=
  OperatorSemanticsStatement ∧ ResponseRegularityStatement ∧ ThmMainNormalStatement

end SFLean.Full.Challenge.Normal
