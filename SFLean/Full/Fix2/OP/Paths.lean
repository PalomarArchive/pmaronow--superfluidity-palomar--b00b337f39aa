module

public import SFLean.Full.Operators.PathInterfaces
public import SFLean.Full.Defs.Paths.Observables

@[expose] public section

/-! Fixed Bose constructions; particle number and length may change the sample type. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs
open SFLean.Full.Operators
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Fix2.OP

def duration (T : Temperature) : Paths.Duration := ⟨T.val⁻¹, inv_pos.mpr T.property⟩

def unitLength : Paths.Length := ⟨1, by norm_num⟩

def configurationStart {N : ℕ} (X : Ambient N) : Paths.Start N := fun i => position X i

def torusLoopLaw (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) :
    Measure (Paths.Sample N L) := Paths.rawBose N L a (duration T)

def firstWinding (N : ℕ) (L : Length) : Paths.Sample N L → ℝ :=
  fun s => Paths.winding N L s 0

def containerLoopLaw (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature) :
    Measure (Paths.ContainerSample N) := Paths.rawContainerBose N unitLength a U (duration T)

def projectedArea (N : ℕ) (n center : R3) : Paths.ContainerSample N → ℝ :=
  Paths.directionalArea N center n

def clampTime (t : ℝ) : Paths.Time :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

def timeLaw : Measure Paths.Time :=
  ((realLebesgue).restrict (Icc 0 1)).map clampTime

def radiusIntegrand (N : ℕ) (n center : R3) (s : Paths.ContainerSample N)
    (t : Paths.Time) : ℝ := ∑ i : Fin N, ‖cross3 n (s.2 t i - center)‖ ^ 2

def radiusTime (N : ℕ) (T : Temperature) (n center : R3) (s : Paths.ContainerSample N) : ℝ :=
  T.val⁻¹ * ∫ t, radiusIntegrand N n center s t ∂timeLaw

def torusKernel : TorusBoseKernel := fun N L a t X Y =>
  if ht : 0 < t then ((Paths.symmetrizedKernel N L a ⟨t, ht⟩ X Y).toReal : ℂ) else 0

def containerKernelMass (N : ℕ) (U : Set R3) (a : ℝ) (β : Paths.Duration)
    (X Y : Ambient N) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
    Paths.euclideanBridge N β (configurationStart X) (fun i => configurationStart Y (σ i))
      (Paths.containerSurvives N unitLength a U)

def containerKernel : ContainerBoseKernel := fun N U a t X Y =>
  if ht : 0 < t then ((containerKernelMass N U a ⟨t, ht⟩ X Y).toReal : ℂ) else 0

def TorusKernelFiniteStatementV2 : Prop :=
  ∀ N L a (β : Paths.Duration) X Y, Paths.symmetrizedKernel N L a β X Y ≠ ⊤

def ContainerKernelFiniteStatementV2 : Prop :=
  ∀ N U a (β : Paths.Duration) X Y, containerKernelMass N U a β X Y ≠ ⊤

def TorusHeatKernelStatementV2 : Prop := TorusHeatKernelIdentity torusKernel

def ContainerHeatKernelStatementV2 : Prop := ContainerHeatKernelIdentity containerKernel

def TorusBoseMassIdentityStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    torusPartition N L a T 0 = torusLoopLaw N L a T univ

def ContainerBoseMassIdentityStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center,
      containerPartition N U a T n center 0 = containerLoopLaw N U a T univ

def TorusBoseTraceIdentityStatementV2 : Prop :=
  TorusKernelFiniteStatementV2 ∧ TorusHeatKernelStatementV2 ∧ TorusBoseMassIdentityStatementV2

def ContainerBoseTraceIdentityStatementV2 : Prop :=
  ContainerKernelFiniteStatementV2 ∧ ContainerHeatKernelStatementV2 ∧
    ContainerBoseMassIdentityStatementV2

def TorusWindingMomentStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    MemLp (firstWinding N L) 2 (torusLoopLaw N L a T)

def ContainerRotationMomentStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 →
      MemLp (projectedArea N n center) 2 (containerLoopLaw N U a T) ∧
      Measurable (radiusTime N T n center) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ s ∂containerLoopLaw N U a T,
        0 ≤ radiusTime N T n center s ∧ radiusTime N T n center s ≤ C

def TorusTwistCharacteristicStatementV2 : Prop :=
  TorusHeatTraceStatement → TorusBoseMassIdentityStatementV2 →
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty → ∀ θ,
    Integrable (fun s => twistPhase (firstWinding N L s) θ) (torusLoopLaw N L a T) ∧
      ((torusPartition N L a T (axialTwist θ)).toReal : ℂ) =
        ∫ s, twistPhase (firstWinding N L s) θ ∂torusLoopLaw N L a T

def ContainerRotationCharacteristicStatementV2 : Prop :=
  ContainerHeatTraceStatement → ContainerBoseMassIdentityStatementV2 →
  ContainerRotationMomentStatementV2 →
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 → ∀ ω,
      Integrable (fun s => rotationPhase (projectedArea N n center s)
        (radiusTime N T n center s) ω) (containerLoopLaw N U a T) ∧
      ((containerPartition N U a T n center ω).toReal : ℂ) =
        ∫ s, rotationPhase (projectedArea N n center s)
          (radiusTime N T n center s) ω ∂containerLoopLaw N U a T

end SFLean.Full.Fix2.OP
