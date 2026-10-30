module

public import SFLean.Full.Fix2.OP.Paths

@[expose] public section

/-! Fixed phase-weighted bridge kernels, separated from their diagonal trace adapters. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs
open SFLean.Full.Operators
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Fix2.OP

def torusPhaseBridge (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (X Y : Configuration N L) (σ : Equiv.Perm (Fin N)) : Measure (Paths.ConfigurationPath N L) :=
  (Paths.torusBridge N L (duration T) (Paths.representative N L X)
    (Paths.representative N L (fun i => Y (σ i)))).restrict (Paths.survives N L a)

def torusPhaseIntegrand (N : ℕ) (L : Length) (σ : Equiv.Perm (Fin N)) (θ : ℝ)
    (x : Paths.ConfigurationPath N L) : ℂ :=
  twistPhase (firstWinding N L (⟨σ, σ.bijective⟩, x)) θ

def torusPhaseKernel (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (θ : ℝ)
    (X Y : Configuration N L) : ℂ :=
  (N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
    ∫ x, torusPhaseIntegrand N L σ θ x ∂torusPhaseBridge N L a T X Y σ

def containerPhaseBridge (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (X Y : Ambient N) (σ : Equiv.Perm (Fin N)) : Measure (Paths.ContainerPath N) :=
  (Paths.euclideanBridge N (duration T) (configurationStart X)
    (fun i => configurationStart Y (σ i))).restrict (Paths.containerSurvives N unitLength a U)

def containerPhaseIntegrand (N : ℕ) (T : Temperature) (n center : R3)
    (σ : Equiv.Perm (Fin N)) (ω : ℝ) (x : Paths.ContainerPath N) : ℂ :=
  rotationPhase (projectedArea N n center (⟨σ, σ.bijective⟩, x))
    (radiusTime N T n center (⟨σ, σ.bijective⟩, x)) ω

def containerPhaseKernel (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) (ω : ℝ) (X Y : Ambient N) : ℂ :=
  (N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
    ∫ x, containerPhaseIntegrand N T n center σ ω x ∂containerPhaseBridge N U a T X Y σ

def TorusPhaseKernelIntegrabilityStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty → ∀ θ X Y σ,
    Integrable (torusPhaseIntegrand N L σ θ) (torusPhaseBridge N L a T X Y σ)

def ContainerPhaseKernelIntegrabilityStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 → ∀ ω X Y σ,
      Integrable (containerPhaseIntegrand N T n center σ ω) (containerPhaseBridge N U a T X Y σ)

def TorusTwistedDiagonalTraceStatementV2 : Prop :=
  TorusPhaseKernelIntegrabilityStatementV2 → TorusHeatTraceStatement →
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty → ∀ θ,
    Integrable (fun X => torusPhaseKernel N L a T θ X X) (torusLaw N L) ∧
      ((torusPartition N L a T (axialTwist θ)).toReal : ℂ) =
        ∫ X, torusPhaseKernel N L a T θ X X ∂torusLaw N L

def TorusTwistedLoopDisintegrationStatementV2 : Prop :=
  TorusPhaseKernelIntegrabilityStatementV2 → TorusHeatTraceStatement →
  TorusBoseMassIdentityStatementV2 →
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty → ∀ θ,
    Integrable (fun s => twistPhase (firstWinding N L s) θ) (torusLoopLaw N L a T) ∧
      (∫ X, torusPhaseKernel N L a T θ X X ∂torusLaw N L) =
        ∫ s, twistPhase (firstWinding N L s) θ ∂torusLoopLaw N L a T

def ContainerRotatingDiagonalTraceStatementV2 : Prop :=
  ContainerPhaseKernelIntegrabilityStatementV2 → ContainerHeatTraceStatement →
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 → ∀ ω,
      Integrable (fun X => containerPhaseKernel N U a T n center ω X X) (ambientLaw N) ∧
        ((containerPartition N U a T n center ω).toReal : ℂ) =
          ∫ X, containerPhaseKernel N U a T n center ω X X ∂ambientLaw N

def ContainerRotatingLoopDisintegrationStatementV2 : Prop :=
  ContainerPhaseKernelIntegrabilityStatementV2 → ContainerHeatTraceStatement →
  ContainerBoseMassIdentityStatementV2 → ContainerRotationMomentStatementV2 →
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 → ∀ ω,
      Integrable (fun s => rotationPhase (projectedArea N n center s)
        (radiusTime N T n center s) ω) (containerLoopLaw N U a T) ∧
      (∫ X, containerPhaseKernel N U a T n center ω X X ∂ambientLaw N) =
        ∫ s, rotationPhase (projectedArea N n center s)
          (radiusTime N T n center s) ω ∂containerLoopLaw N U a T

theorem torusTwistCharacteristicFromV2 (hkernel : TorusPhaseKernelIntegrabilityStatementV2)
    (htrace : TorusTwistedDiagonalTraceStatementV2)
    (hloop : TorusTwistedLoopDisintegrationStatementV2) : TorusTwistCharacteristicStatementV2 := by
  intro hheat hmass N hN L a T ha hne θ
  obtain ⟨_, heq⟩ := htrace hkernel hheat N hN L a T ha hne θ
  obtain ⟨hi, hlo⟩ := hloop hkernel hheat hmass N hN L a T ha hne θ
  exact ⟨hi, heq.trans hlo⟩

theorem containerRotationCharacteristicFromV2 (hkernel : ContainerPhaseKernelIntegrabilityStatementV2)
    (htrace : ContainerRotatingDiagonalTraceStatementV2)
    (hloop : ContainerRotatingLoopDisintegrationStatementV2) :
    ContainerRotationCharacteristicStatementV2 := by
  intro hheat hmass hmoment N hN U a T hopen hb ha hne n center hn ω
  obtain ⟨_, heq⟩ := htrace hkernel hheat N hN U a T hopen hb ha hne n center hn ω
  obtain ⟨hi, hlo⟩ := hloop hkernel hheat hmass hmoment N hN U a T hopen hb ha hne n center hn ω
  exact ⟨hi, heq.trans hlo⟩

end SFLean.Full.Fix2.OP
