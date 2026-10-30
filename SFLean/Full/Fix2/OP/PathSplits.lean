module

public import SFLean.Full.Fix2.OP.Paths

@[expose] public section

/-! Analytic leaves for fixed kernels, trace diagonals, and path moments. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs
open SFLean.Full.Operators
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Fix2.OP

def TorusDiagonalTraceStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    torusPartition N L a T 0 =
      ∫⁻ X, Paths.symmetrizedKernel N L a (duration T) X X ∂torusLaw N L

def TorusLoopDisintegrationStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    torusLoopLaw N L a T univ =
      ∫⁻ X, Paths.symmetrizedKernel N L a (duration T) X X ∂torusLaw N L

def ContainerDiagonalTraceStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center,
      containerPartition N U a T n center 0 =
        ∫⁻ X, containerKernelMass N U a (duration T) X X ∂ambientLaw N

def ContainerLoopDisintegrationStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty →
      containerLoopLaw N U a T univ =
        ∫⁻ X, containerKernelMass N U a (duration T) X X ∂ambientLaw N

theorem torusBoseMassIdentityFromV2 (htrace : TorusDiagonalTraceStatementV2)
    (hloop : TorusLoopDisintegrationStatementV2) : TorusBoseMassIdentityStatementV2 := by
  intro N hN L a T ha hne
  exact (htrace N hN L a T ha hne).trans (hloop N hN L a T ha hne).symm

theorem containerBoseMassIdentityFromV2 (htrace : ContainerDiagonalTraceStatementV2)
    (hloop : ContainerLoopDisintegrationStatementV2) : ContainerBoseMassIdentityStatementV2 := by
  intro N hN U a T hopen hb ha hne n center
  exact (htrace N hN U a T hopen hb ha hne n center).trans
    (hloop N hN U a T hopen hb ha hne).symm

theorem torusBoseTraceIdentityFromV2 (hfinite : TorusKernelFiniteStatementV2)
    (hkernel : TorusHeatKernelStatementV2) (htrace : TorusDiagonalTraceStatementV2)
    (hloop : TorusLoopDisintegrationStatementV2) : TorusBoseTraceIdentityStatementV2 :=
  ⟨hfinite, hkernel, torusBoseMassIdentityFromV2 htrace hloop⟩

theorem containerBoseTraceIdentityFromV2 (hfinite : ContainerKernelFiniteStatementV2)
    (hkernel : ContainerHeatKernelStatementV2) (htrace : ContainerDiagonalTraceStatementV2)
    (hloop : ContainerLoopDisintegrationStatementV2) : ContainerBoseTraceIdentityStatementV2 :=
  ⟨hfinite, hkernel, containerBoseMassIdentityFromV2 htrace hloop⟩

def TorusWindingMeasurableStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    AEStronglyMeasurable (firstWinding N L) (torusLoopLaw N L a T)

def TorusWindingSquareStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    Integrable (fun s => firstWinding N L s ^ 2) (torusLoopLaw N L a T)

def ContainerAreaMeasurableStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 →
      AEStronglyMeasurable (projectedArea N n center) (containerLoopLaw N U a T)

def ContainerAreaSquareStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 →
      Integrable (fun s => projectedArea N n center s ^ 2) (containerLoopLaw N U a T)

def ContainerRadiusTimeBoundStatementV2 : Prop :=
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 →
      (∀ s, Integrable (radiusIntegrand N n center s) timeLaw) ∧
      Measurable (radiusTime N T n center) ∧
      ∀ R : ℝ, 0 ≤ R → (∀ x ∈ U, ‖x - center‖ ≤ R) →
        ∀ᵐ s ∂containerLoopLaw N U a T,
          0 ≤ radiusTime N T n center s ∧
          radiusTime N T n center s ≤ T.val⁻¹ * (N : ℝ) * R ^ 2

theorem torusWindingMomentFromV2 (hmeas : TorusWindingMeasurableStatementV2)
    (hsquare : TorusWindingSquareStatementV2) : TorusWindingMomentStatementV2 := by
  intro N hN L a T ha hne
  exact (memLp_two_iff_integrable_sq (hmeas N hN L a T ha hne)).mpr
    (hsquare N hN L a T ha hne)

theorem containerRotationMomentFromV2 (hmeas : ContainerAreaMeasurableStatementV2)
    (hsquare : ContainerAreaSquareStatementV2) (hradius : ContainerRadiusTimeBoundStatementV2) :
    ContainerRotationMomentStatementV2 := by
  intro N hN U a T hopen hb ha hne n center hn
  obtain ⟨hi, hm, hbound⟩ := hradius N hN U a T hopen hb ha hne n center hn
  refine ⟨(memLp_two_iff_integrable_sq
    (hmeas N hN U a T hopen hb ha hne n center hn)).mpr
    (hsquare N hN U a T hopen hb ha hne n center hn), hm, ?_⟩
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let S := max (R + ‖center‖) 0
  have hS : 0 ≤ S := le_max_right _ _
  have hUS : ∀ x ∈ U, ‖x - center‖ ≤ S := by
    intro x hx
    calc
      ‖x - center‖ ≤ ‖x‖ + ‖center‖ := norm_sub_le x center
      _ ≤ R + ‖center‖ := by linarith [hR x hx]
      _ ≤ S := le_max_left _ _
  exact ⟨T.val⁻¹ * (N : ℝ) * S ^ 2,
    mul_nonneg (mul_nonneg (inv_nonneg.mpr T.property.le) (Nat.cast_nonneg N)) (sq_nonneg S),
    hbound S hS hUS⟩

end SFLean.Full.Fix2.OP
