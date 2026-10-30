module

public import SFLean.Full.ThermalLocal.Nodes

@[expose] public section

/-! Second-level leaves for the single-obstacle estimates, P:3374–3391. -/
noncomputable section
open MeasureTheory Set
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

def MeshConditions (p : Parameters) : Prop :=
  0 < halfMesh p ∧ radius p ≤ 1 ∧ radius p*oscillationBound p ≤ 1 ∧
  meshDuration p ≤ radius p^2 ∧ (halfMesh p : ℝ)*radius p^2 ≤ 2*p.t ∧
  2*meshDuration p ≤ p.D⁻¹ ∧ 8*p.t ≤ (halfMesh p : ℝ)*p.D⁻¹ ∧
  26/(halfMesh p : ℝ) ≤ radius p ∧ radius p+2*endpointScale p < closeScale p
def meshError (p : Parameters) : ℝ :=
  p.Creg*p.t*radius p + radius p*(1+oscillationBound p)^3 / Real.sqrt (p.D⁻¹/2)
def BridgeScaleEventuallyStatement : Prop :=
  ∀ A b t : ℝ, 0 < A → 0 < b → 0 < t →
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D α : ℝ, D₀ ≤ D → 0 < α → α ≤ A →
    ∀ C ell theta H : ℝ, MeshConditions (Parameters.mk D α t b C ell theta H)
def CollisionScaleStatement : Prop :=
  ∀ Q₀ C : ℝ, 0 < Q₀ → 1 ≤ C → ∃ Q : ℝ, 0 < Q ∧
    ∀ p : Parameters, p.Creg = C → 1 ≤ p.D → 0 ≤ p.t → 0 ≤ radius p →
      Q₀*meshError p ≤ Q*singleError p
def TrialMeshCollisionStatement : Prop :=
  ∃ Q : ℝ, 0 < Q ∧ ∀ (p : Parameters) (L : Length), GeometryConditions L p →
    50 < L.val → 0 ≤ p.Creg → MeshConditions p →
    ∀ (c y z : Point) (j : Fin 7), y ∈ targetCell c 0 → ‖euclideanPoint (z-c)‖ ≤ 3 →
    ∀ obstacle : C(Time, Torus L), regular L p obstacle →
    closeScale p < torusDistance L (projectPoint L y) (obstacle zeroTime) →
    closeScale p < torusDistance L (projectPoint L z) (obstacle oneTime) →
    (∫⁻ u in targetCell c j, trialLaw p.t y z u
      {f | f ∈ trialCutoff p c ∧ ∃ s : Time,
        torusDistance L (projectPoint L (f s)) (obstacle s) ≤ radius p} ∂coordinateLebesgue) ≤
      ENNReal.ofReal (Q*meshError p)
def ReferenceMeshCollisionStatement : Prop :=
  ∃ Q : ℝ, 0 < Q ∧ ∀ (p : Parameters) (L : Length), GeometryConditions L p →
    50 < L.val → 0 ≤ p.Creg → MeshConditions p →
    ∀ c y z : Point, y ∈ targetCell c 0 → ‖euclideanPoint (z-c)‖ ≤ 3 →
    ∀ obstacle : C(Time, Torus L), regular L p obstacle →
    closeScale p < torusDistance L (projectPoint L y) (obstacle zeroTime) →
    closeScale p < torusDistance L (projectPoint L z) (obstacle oneTime) →
    referenceLaw p.t y z {f | f ∈ trialCutoff p c ∧ ∃ s : Time,
      torusDistance L (projectPoint L (f s)) (obstacle s) ≤ radius p} ≤
      ENNReal.ofReal (Q*meshError p)

end SFLean.Full.ThermalLocal
