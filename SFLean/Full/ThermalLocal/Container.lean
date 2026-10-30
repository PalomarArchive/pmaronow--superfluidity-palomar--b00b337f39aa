module

public import SFLean.Full.ThermalLocal.Trials

@[expose] public section

/-! Euclidean certificate events and useful labels for arbitrary containers, P:3426–3460. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

def integerCenter (v : Fin 3 → ℤ) : R3 := WithLp.toLp 2 (fun j => (v j : ℝ))
def integerPoint (v : Fin 3 → ℤ) : Point := fun j => (v j : ℝ)
def containerCell (c : R3) : Set R3 :=
  {u | ∀ j, u j-c j ∈ Ico (-1/2:ℝ) (1/2)}
def containerStarts {N : ℕ} (c : R3) (X : Start N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => X i ∈ containerCell c)
def containerCloseLabels {N : ℕ} (s : ℝ) (c : R3) (X : Start N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => ‖X i-c‖ ≤ 5 ∧ ∃ j, j ≠ i ∧ ‖X i-X j‖ ≤ s)
def containerVisits {N : ℕ} (c : R3) (i : Fin N) (x : ContainerPath N) : Prop :=
  ∃ t : Time, ‖x t i-c‖ ≤ 12
def containerVisitors {N : ℕ} (c : R3) (x : ContainerPath N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => containerVisits c i x)
def containerLongVisitors {N : ℕ} (c : R3) (x : ContainerPath N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => containerVisits c i x ∧
    1 < euclideanDiameter zeroTime oneTime (containerParticlePath N x i))
def containerCertificate {N : ℕ} (p : Parameters) (v : Fin 3 → ℤ) (x : ContainerPath N) : Prop :=
  p.ell*p.D ≤ ((containerStarts (integerCenter v) (x zeroTime)).card : ℝ) ∧
  ((containerCloseLabels (closeScale p) (integerCenter v) (x zeroTime)).card : ℝ) < p.theta*p.D ∧
  ((containerCloseLabels (closeScale p) (integerCenter v) (x oneTime)).card : ℝ) < p.theta*p.D ∧
  ((containerVisitors (integerCenter v) x).card : ℝ) ≤ p.H*p.D ∧
  (∀ i, containerVisits (integerCenter v) i x → regularLift p (containerParticlePath N x i)) ∧
  ((containerLongVisitors (integerCenter v) x).card : ℝ) < p.theta*p.D
def containerEligible {N : ℕ} (p : Parameters) (v : Fin 3 → ℤ) (i : Fin N)
    (x : ContainerPath N) : Prop :=
  x zeroTime i ∈ containerCell (integerCenter v) ∧ ‖x oneTime i-integerCenter v‖ ≤ 3 ∧
  (∀ j, j ≠ i → closeScale p < ‖x zeroTime i-x zeroTime j‖ ∧
    closeScale p < ‖x oneTime i-x oneTime j‖) ∧
  regularLift p (containerParticlePath N x i) ∧ ∀ s : Time, ‖x s i-integerCenter v‖ ≤ 10
def containerEligibleLabels {N : ℕ} (p : Parameters) (v : Fin 3 → ℤ)
    (x : ContainerPath N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => containerEligible p v i x)
def containerSuccess {N : ℕ} (p : Parameters) (v : Fin 3 → ℤ) (x : ContainerPath N)
    (i : Fin N) : Set Curve :=
  {f | f ∈ trialCutoff p (integerPoint v) ∧ ∀ j, j ≠ i → ∀ s : Time,
    radius p < ‖euclideanPoint (f s)-x s j‖}
def containerStrong {N : ℕ} (p : Parameters) (v : Fin 3 → ℤ) (x : ContainerPath N)
    (i : Fin N) : Prop :=
  ∀ j : Fin 7, ENNReal.ofReal (99/100:ℝ) ≤ (coordinateLebesgue.restrict (targetCell (integerPoint v) j))
    {u | ENNReal.ofReal (9/10:ℝ) ≤ trialLaw p.t (fun k => x zeroTime i k)
      (fun k => x oneTime i k) u (containerSuccess p v x i)}
def containerUsefulLabels {N : ℕ} (p : Parameters) (v : Fin 3 → ℤ)
    (x : ContainerPath N) : Finset (Fin N) := by
  classical
  exact (containerEligibleLabels p v x).filter (containerStrong p v x)
def interior (U : Set R3) (R : ℝ) (v : Fin 3 → ℤ) : Prop :=
  integerCenter v ∈ U ∧ ∀ z ∉ U, R ≤ ‖z-integerCenter v‖
def containerJointBound {N : ℕ} (p : Parameters) (U : Set R3) (R : ℝ)
    (μ : Measure (ContainerPath N)) (base : ℝ) : Prop :=
  ∀ A : Finset (Fin 3 → ℤ), (∀ v ∈ A, interior U R v) →
    μ {x | ∀ v ∈ A, ¬containerCertificate p v x} ≤ ENNReal.ofReal (base ^ A.card)
def ContainerParametersReady (p : Parameters) : Prop :=
  0 < p.D ∧ 0 < p.α ∧ 0 < p.t ∧ 0 < p.b ∧ p.D⁻¹ ≤ p.t

end SFLean.Full.ThermalLocal
