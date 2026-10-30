module

public import SFLean.Full.Challenge.V2.StiffnessDefinitions
public import SFLean.Full.Fix2.SAND.Dirichlet
public import SFLean.Full.Entropy.SSA
public import SFLean.Full.Entropy.Mixture

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.SUPT
open SFLean.Full.Challenge.V2.Stiffness
open Paths
open SFLean.Full.Thermal.Sandwich

/-- The flat charts used by all finite torus color sectors. -/
def torusCharts (L : Length) : SFLean.Full.Fix2.SAND.FlatCharts (Torus L) 3 where
  project := Paths.project L
  representative := fun x => Paths.representative 1 L (fun _ => x) 0
  cell := {x | ∀ c, x c ∈ Ico 0 L.val}

def mixedPaths (N : ℕ) (u : Duration) (a : Fin N → ℝ)
    (X Y : Start N) (w : Direction N → Noise) : ContainerPath N :=
  ⟨fun s i => WithLp.toLp 2 (fun c => X i c + s.val*(Y i c-X i c) +
    Real.sqrt (2*u.val*a i)*Paths.bridge (w (i,c)) s), by fun_prop⟩

def mixedEuclideanBridge (N : ℕ) (u : Duration) (a : Fin N → ℝ)
    (ha : ∀ i, 0 < a i) (X Y : Start N) : Measure (ContainerPath N) :=
  (∏ i, ENNReal.ofReal (heatDensity ⟨u.val*a i, mul_pos u.property (ha i)⟩
    (Y i-X i))) • (independentNoise N).map (mixedPaths N u a X Y)

def mixedTorusBridge (N : ℕ) (L : Length) (u : Duration) (a : Fin N → ℝ)
    (ha : ∀ i, 0 < a i) (X Y : Configuration N L) : Measure (ConfigurationPath N L) :=
  Measure.sum (fun k : Sector N =>
    (mixedEuclideanBridge N u a ha (Paths.representative N L X)
      (liftedEndpoint N L (Paths.representative N L Y) k)).map (projectedPath N L))

def unitTimeLaw : Measure ℝ := Operators.realLebesgue.restrict (Icc 0 1)

def pathPotential {N : ℕ} {L : Length} (V : Configuration N L → ℝ)
    (x : ConfigurationPath N L) : ℝ :=
  ∫ u, V (x (Thermal.clampTime u)) ∂unitTimeLaw

def colorCoefficients {N C : ℕ} (σ : Assignment N C) : Fin N → ℝ :=
  kineticCoefficient 3 σ

theorem colorCoefficients_pos {N C : ℕ} (σ : Assignment N C) (i : Fin N) :
    0 < colorCoefficients σ i := by
  unfold colorCoefficients kineticCoefficient
  cases σ i <;> norm_num

def colorPathKernel {N C : ℕ} (L : Length) (B : ColorGeometry (Torus L) N C)
    (σ : Assignment N C) (V : Configuration N L → ℝ) (u : Duration)
    (X Y : Configuration N L) : ℝ≥0∞ :=
  ∫⁻ x in {x | ∀ s, x s ∈ colorAllowed B σ},
    ENNReal.ofReal (Real.exp (-u.val*(sectorGap B σ + pathPotential V x)))
    ∂mixedTorusBridge N L u (colorCoefficients σ) (colorCoefficients_pos σ) X Y

/-- Bounded real potentials on a linked compact-smooth-core form. -/
def fieldLinked {N C : ℕ} {L : Length} (B : ColorGeometry (Torus L) N C)
    (D : SFLean.Full.Fix2.SAND.SectorData (d := 3) B)
    (σ : Assignment N C) (V : Configuration N L → ℝ)
    (K : Hamiltonian (SectorSpace B σ) (D.index σ)) : Prop :=
  formDomain K = formDomain (D.K σ) ∧
  ∀ f ∈ formDomain K, ∀ g ∈ formDomain K,
    Integrable (fun x => star (f x) * (V x : ℂ) * g x)
      (B.law.restrict (colorAllowed B σ)) ∧
    formPair K f g = formPair (D.K σ) f g +
      ∫ x, star (f x) * (V x : ℂ) * g x ∂B.law.restrict (colorAllowed B σ)

/-- Scalar exit-killed FK, only at coefficients 1 and 3 and bounded real fields.
The form construction and its spectral summability are premises, not outputs. -/
def ScalarFKStatement : Prop :=
  ∀ (N C : ℕ) (L : Length) (B : ColorGeometry (Torus L) N C)
    (D : SFLean.Full.Fix2.SAND.SectorData (d := 3) B),
    SFLean.Full.Fix2.SAND.GeometricRealization B (torusCharts L) → ColorBounds B →
    SFLean.Full.Fix2.SAND.DirichletLinked B (torusCharts L) 3 D →
    ∀ σ (V : Configuration N L → ℝ), Measurable V →
    (∃ M : ℝ, ∀ X, |V X| ≤ M) →
    ∀ (K : Hamiltonian (SectorSpace B σ) (D.index σ)), HeatRegular K →
    fieldLinked B D σ V K → ∀ u : Duration,
    (∀ᵐ xy ∂B.law.prod B.law, colorPathKernel L B σ V u xy.1 xy.2 ≠ ⊤) ∧
    RealKernelRepresents (B.law.restrict (colorAllowed B σ)) (heat K u.val)
      (fun X Y => (colorPathKernel L B σ V u X Y).toReal)

/-- The Hilbert--Schmidt product formula, with the represented operators supplied. -/
def ProductTraceStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (G : Set (Configuration N L)), MeasurableSet G →
    KernelProductTraceStatement.{0,0} ((torusLebesgue N L).restrict G)

/-- Only the countable coordinate Hilbert space is needed after basis transport. -/
def EntropySSAStatement : Prop :=
  SFLean.Full.Entropy.StrongSubadditivityStatement ℕ ℕ ℕ

/-- Erasure of the finite mixture register on a separable output space. -/
def MixtureDPIStatement : Prop :=
  SFLean.Full.Entropy.CommonMixtureStatement (SFLean.Full.Entropy.coordinateBasis ℕ)

end SFLean.Full.Contrib.SUPT
