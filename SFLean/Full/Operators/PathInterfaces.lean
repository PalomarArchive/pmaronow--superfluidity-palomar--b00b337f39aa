module

public import SFLean.Full.Operators.GibbsNodes
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

/-! Explicit unnormalized path-law interfaces. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

abbrev TorusPathLaw (P : Type*) [MeasurableSpace P] :=
  ∀ (_N : ℕ) (_L : Length), ℝ → Temperature → Measure P
abbrev TorusWinding (P : Type*) := ∀ (_N : ℕ) (_L : Length), ℝ → Temperature → P → ℝ
abbrev ContainerPathLaw (P : Type*) [MeasurableSpace P] :=
  ∀ (_N : ℕ) (_U : Set R3), ℝ → Temperature → Measure P
abbrev ContainerPathObservable (P : Type*) :=
  ∀ (_N : ℕ) (_U : Set R3), ℝ → Temperature → R3 → R3 → P → ℝ

def twistPhase (w : ℝ) (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ * w : ℝ))

def rotationPhase (area radiusTime : ℝ) (ω : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (ω * area : ℝ) + ((ω ^ 2 / 4 * radiusTime : ℝ) : ℂ))

abbrev TorusBoseKernel :=
  ∀ (N : ℕ) (L : Length), ℝ → ℝ → Configuration N L → Configuration N L → ℂ
abbrev ContainerBoseKernel :=
  ∀ (N : ℕ) (_U : Set R3), ℝ → ℝ → Ambient N → Ambient N → ℂ

def TorusHeatKernelIdentity (K : TorusBoseKernel) : Prop :=
  ∀ N, 0 < N → ∀ L a, 0 < a → (torusAllowed N L a).Nonempty → ∀ t : ℝ, 0 < t →
    ∀ f g : torusSpace N L a,
      Integrable (fun z => star ((g : TorusL2 N L) z.1) * K N L a t z.1 z.2 *
        (f : TorusL2 N L) z.2) ((torusLaw N L).prod (torusLaw N L)) ∧
      inner ℂ (g : TorusL2 N L)
        (heatOperator (torusFormDomain N L a) kinetic kineticPair t (f : TorusL2 N L)) =
      ∫ z, star ((g : TorusL2 N L) z.1) * K N L a t z.1 z.2 * (f : TorusL2 N L) z.2
        ∂((torusLaw N L).prod (torusLaw N L))

def ContainerHeatKernelIdentity (K : ContainerBoseKernel) : Prop :=
  ∀ N, 0 < N → ∀ U a, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ t : ℝ, 0 < t → ∀ f g : containerSpace N U a,
      Integrable (fun z => star ((g : ContainerL2 N) z.1) * K N U a t z.1 z.2 *
        (f : ContainerL2 N) z.2) ((ambientLaw N).prod (ambientLaw N)) ∧
      inner ℂ (g : ContainerL2 N)
        (heatOperator (containerFormDomain N U a) kinetic kineticPair t (f : ContainerL2 N)) =
      ∫ z, star ((g : ContainerL2 N) z.1) * K N U a t z.1 z.2 * (f : ContainerL2 N) z.2
        ∂((ambientLaw N).prod (ambientLaw N))

section Paths
variable {P : Type*} [MeasurableSpace P]

/-- The Bose normalization contains the literal particle-permutation average in the supplied law. -/
def TorusBoseMassIdentity (ν : TorusPathLaw P) : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    torusPartition N L a T 0 = ν N L a T Set.univ

def ContainerBoseMassIdentity (ν : ContainerPathLaw P) : Prop :=
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center,
      containerPartition N U a T n center 0 = ν N U a T Set.univ

/-- Supplied K is the killed, permutation-averaged bridge kernel; ν is its Bose loop law. -/
def TorusBoseTraceIdentityStatement (ν : TorusPathLaw P) (K : TorusBoseKernel) : Prop :=
  TorusHeatKernelIdentity K ∧ TorusBoseMassIdentity ν

def ContainerBoseTraceIdentityStatement (ν : ContainerPathLaw P) (K : ContainerBoseKernel) : Prop :=
  ContainerHeatKernelIdentity K ∧ ContainerBoseMassIdentity ν

def TorusWindingMomentStatement (ν : TorusPathLaw P) (w : TorusWinding P) : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    MemLp (w N L a T) 2 (ν N L a T)

def ContainerRotationMomentStatement (ν : ContainerPathLaw P)
    (area radiusTime : ContainerPathObservable P) : Prop :=
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 →
      MemLp (area N U a T n center) 2 (ν N U a T) ∧
      Measurable (radiusTime N U a T n center) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ p ∂ν N U a T,
        0 ≤ radiusTime N U a T n center p ∧ radiusTime N U a T n center p ≤ C

def TorusTwistCharacteristicStatement (ν : TorusPathLaw P) (w : TorusWinding P) : Prop :=
  TorusHeatTraceStatement → TorusBoseMassIdentity ν →
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty → ∀ θ,
    Integrable (fun p => twistPhase (w N L a T p) θ) (ν N L a T) ∧
      ((torusPartition N L a T (axialTwist θ)).toReal : ℂ) =
        ∫ p, twistPhase (w N L a T p) θ ∂ν N L a T

def ContainerRotationCharacteristicStatement (ν : ContainerPathLaw P)
    (area radiusTime : ContainerPathObservable P) : Prop :=
  ContainerHeatTraceStatement → ContainerBoseMassIdentity ν →
  ContainerRotationMomentStatement ν area radiusTime →
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 → ∀ ω,
      Integrable (fun p => rotationPhase (area N U a T n center p)
        (radiusTime N U a T n center p) ω) (ν N U a T) ∧
      ((containerPartition N U a T n center ω).toReal : ℂ) =
        ∫ p, rotationPhase (area N U a T n center p)
          (radiusTime N U a T n center p) ω ∂ν N U a T

/-- The radiusTime parameter is the physical integral of the sum of squared axis distances. -/
def TwistDerivativeDominationStatement : Prop :=
  ∀ (μ : Measure P) (w : P → ℝ), μ Set.univ ≠ ⊤ → MemLp w 2 μ →
    (∀ p, ContDiff ℝ 2 (fun θ => twistPhase (w p) θ)) ∧
    (∀ θ, AEStronglyMeasurable (fun p => twistPhase (w p) θ) μ) ∧
    ∀ r : ℝ, 0 < r → ∃ M : P → ℝ, Integrable M μ ∧
      ∀ j : ℕ, j ≤ 2 → ∀ θ ∈ Icc (-r) r,
        AEStronglyMeasurable (fun p => iteratedDeriv j (fun s => twistPhase (w p) s) θ) μ ∧
        ∀ᵐ p ∂μ, ‖iteratedDeriv j (fun s => twistPhase (w p) s) θ‖ ≤ M p

def RotationDerivativeDominationStatement : Prop :=
  ∀ (μ : Measure P) (area radiusTime : P → ℝ), μ Set.univ ≠ ⊤ →
    MemLp area 2 μ → Measurable radiusTime →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ p ∂μ, 0 ≤ radiusTime p ∧ radiusTime p ≤ C) →
    (∀ p, ContDiff ℝ 2 (fun ω => rotationPhase (area p) (radiusTime p) ω)) ∧
    (∀ ω, AEStronglyMeasurable (fun p => rotationPhase (area p) (radiusTime p) ω) μ) ∧
    ∀ r : ℝ, 0 < r → ∃ M : P → ℝ, Integrable M μ ∧
      ∀ j : ℕ, j ≤ 2 → ∀ ω ∈ Icc (-r) r,
        AEStronglyMeasurable
          (fun p => iteratedDeriv j (fun s => rotationPhase (area p) (radiusTime p) s) ω) μ ∧
        ∀ᵐ p ∂μ, ‖iteratedDeriv j (fun s => rotationPhase (area p) (radiusTime p) s) ω‖ ≤ M p

def DominatedC2IntegralStatement : Prop :=
  ∀ (μ : Measure P) (g : ℝ → P → ℂ),
    (∀ p, ContDiff ℝ 2 (fun x => g x p)) →
    (∀ x, AEStronglyMeasurable (g x) μ) →
    (∀ r : ℝ, 0 < r → ∃ M : P → ℝ, Integrable M μ ∧
      ∀ j : ℕ, j ≤ 2 → ∀ x ∈ Icc (-r) r,
        AEStronglyMeasurable (fun p => iteratedDeriv j (fun s => g s p) x) μ ∧
        ∀ᵐ p ∂μ, ‖iteratedDeriv j (fun s => g s p) x‖ ≤ M p) →
    ContDiff ℝ 2 (fun x => (∫ p, g x p ∂μ).re)
end Paths

def FreeEnergyC2TransferStatement : Prop :=
  ∀ (T : Temperature) (Z : ℝ → ℝ≥0∞),
    (∀ x, Z x ≠ 0 ∧ Z x ≠ ⊤) → ContDiff ℝ 2 (fun x => (Z x).toReal) →
      ContDiff ℝ 2 (fun x => freeEnergy T (Z x))

def TorusC2Statement : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    ContDiff ℝ 2 (torusFreeEnergy N L a T)

def ContainerC2Statement : Prop :=
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 →
      ContDiff ℝ 2 (rotatingFreeEnergy N U a T n center)

end SFLean.Full.Operators
