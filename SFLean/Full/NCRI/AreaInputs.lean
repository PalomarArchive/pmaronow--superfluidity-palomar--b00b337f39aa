module

public import SFLean.Full.NCRI.GeometryNodes

@[expose] public section

/-! Exact interfaces to AREA and MAG; none of these results is part of the supply input. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

def bridgeArea (y : R3) (w : Path) : ℝ := (SFLean.Full.Defs.Paths.singleArea y w) 2
def bridgeLaw (δ : Duration) (y z : R3) : Measure Path :=
  SFLean.Full.Defs.Paths.singleBridge δ y z
def bridgeMeasure (δ : Duration) (y z : R3) : Measure Path :=
  ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity δ (z-y)) • bridgeLaw δ y z
def bridgeMoment (δ R : ℝ) : ℝ :=
  (4*Real.pi*δ) ^ (-(3/2) : ℝ) * Real.sqrt (δ^2/3 + δ*R^2/6)
def conditionalAreaConstant (δ zminus : ℝ) : ℝ := 2*bridgeMoment δ 40/zminus
def areaError (δ zminus : ℝ) : ℝ := 57+2*conditionalAreaConstant δ zminus
def gainConstant : ℝ := (2 : ℝ)^(-14 : ℤ) / 1000
def containerConstant (R Csharp δ : ℝ) : ℝ := gainConstant^2*R^5/(2*Csharp*δ)
def lowerRowMass (t : ℝ) : ℝ :=
  (98/100 : ℝ)*(9/10 : ℝ)^2 *
    ((4*Real.pi*t) ^ (-(3/2) : ℝ)*Real.exp (-100/t))^2
def slabArea {N : ℕ} (x : ConfigurationPath N) : ℝ :=
  ∑ i : Fin N, bridgeArea 0 (particle x i)

/-- Lemma 11.4, including generator Δ and the half-area convention. -/
def BridgeExactMomentStatement : Prop :=
  ∀ (δ : Duration) (y d : R3),
    IsProbabilityMeasure (bridgeLaw δ y (y+d)) ∧
    MemLp (bridgeArea y) 2 (bridgeLaw δ y (y+d)) ∧
    Integrable (bridgeArea y) (bridgeLaw δ y (y+d)) ∧
    Integrable (fun w => bridgeArea y w ^ 2) (bridgeLaw δ y (y+d)) ∧
    (∫ w, bridgeArea y w ∂bridgeLaw δ y (y+d)) = 0 ∧
    (∫ w, bridgeArea y w ^ 2 ∂bridgeLaw δ y (y+d)) =
      δ.val^2/3 + δ.val*(d 0^2+d 1^2)/6
def BridgeL1Statement : Prop :=
  ∀ (δ : Duration) (y d : R3) (R : ℝ), 0 ≤ R → ‖d‖ ≤ R →
    Integrable (fun w => |bridgeArea y w|) (bridgeMeasure δ y (y+d)) ∧
    (∫ w, |bridgeArea y w| ∂bridgeMeasure δ y (y+d)) ≤ bridgeMoment δ.val R
def BridgeReferenceStatement : Prop :=
  ∀ (δ : Duration) (y z x₀ : R3), ∀ᵐ w ∂bridgeLaw δ y z,
    bridgeArea x₀ w = (1/2 : ℝ)*
      (SFLean.Full.Defs.Paths.cross3 (y-x₀) (z-y)) 2 + bridgeArea y w
def SlabL2Statement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (δ : Duration),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    δ.val < T.val⁻¹ → MemLp slabArea 2 (slabLaw Ω N L a T δ)
def ContainerAreaL2Statement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    IsProbabilityMeasure (law Ω N L a T) ∧ MemLp (area N) 2 (law Ω N L a T)
def CovarianceRayleighStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    ∀ n : R3, SFLean.Full.Defs.Paths.rayleigh (covariance Ω N L a T) n =
      directionalVariance Ω N L a T n
def RotationLawStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (Q : Rotation),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    properRotation Q →
    Measurable (rotatedSample Q : Sample N → Sample N) ∧
    mass (rotate Q Ω) N L a T = mass Ω N L a T ∧
    law (rotate Q Ω) N L a T = (law Ω N L a T).map (rotatedSample Q)
def RotationAreaStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (Q : Rotation),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    properRotation Q → ∀ᵐ x ∂law Ω N L a T,
      area N (rotatedSample Q x) = Q (area N x)
def DirectionalRotationStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (Q : Rotation),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    properRotation Q → ∀ n : R3,
      directionalVariance (rotate Q Ω) N L a T (Q n) =
        directionalVariance Ω N L a T n
def AlignDirectionStatement : Prop :=
  ∀ n : R3, ‖n‖ = 1 → ∃ Q : Rotation, properRotation Q ∧ Q n = e3
def RotatedConfigurationStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (Q : Rotation),
    (configuration Ω N L a).Nonempty → (configuration (rotate Q Ω) N L a).Nonempty

/-- MAG supplies the response of the actual rotating form free energy. -/
def RotationIdentityStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    ∀ n x₀ : R3, ‖n‖ = 1 →
      ContDiff ℝ 2 (SFLean.Full.Operators.physicalRotatingFreeEnergy N Ω L a T n x₀) ∧
      0 ≤ inertia Ω N L a T n x₀ ∧
      classicalInertia Ω N L a T n x₀ - inertia Ω N L a T n x₀ =
        T.val*directionalVariance Ω N L a T n
def ClassicalInertiaStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    ∀ n x₀ : R3, ‖n‖ = 1 → 0 < radius Ω x₀ ∧
      0 < classicalInertia Ω N L a T n x₀ ∧
      classicalInertia Ω N L a T n x₀ ≤ (N : ℝ)*L.val^2*radius Ω x₀^2/2

def scaleLength (s : ℝ) (hs : 0 < s) (L : Length) : Length :=
  ⟨L.val/s, div_pos L.property hs⟩
def scaleTemperature (s : ℝ) (hs : 0 < s) (T : Temperature) : Temperature :=
  ⟨s^2*T.val, mul_pos (sq_pos_of_pos hs) T.property⟩
/-- Lemma 11.9: law transport is separate from the covariance scaling consequence. -/
def DilationLawStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    ∀ s : ℝ, ∀ hs : 0 < s,
    law Ω N L a T =
      (law Ω N (scaleLength s hs L) (a/s) (scaleTemperature s hs T)).map (scaledSample s)
def DilationVarianceStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    ∀ s : ℝ, ∀ hs : 0 < s, ∀ n : R3,
    directionalVariance Ω N L a T n = s^4 * directionalVariance Ω N
      (scaleLength s hs L) (a/s) (scaleTemperature s hs T) n

end SFLean.Full.NCRI
