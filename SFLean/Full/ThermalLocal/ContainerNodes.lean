module

public import SFLean.Full.ThermalLocal.Nodes
public import SFLean.Full.ThermalLocal.Container

@[expose] public section

/-! Small geometric leaves for transferring the proved torus argument to Euclidean paths. -/
noncomputable section
open MeasureTheory Set
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

def ContainerMeasurableStatement : Prop :=
  ∀ (N : ℕ) (p : Parameters) (v : Fin 3 → ℤ),
    MeasurableSet {x : ContainerPath N | containerCertificate p v x} ∧
    ∀ i : Fin N, MeasurableSet {x : ContainerPath N | containerEligible p v i x}
def FiniteContainerChartStatement : Prop :=
  ∀ (N : ℕ) (p : Parameters), ContainerParametersReady p →
    ∀ (v : Fin 3 → ℤ) (x : ContainerPath N),
    ∃ (K : ℕ) (L : Length) (w : Fin 3 → Fin K), 100 ≤ K ∧ L.val = (K : ℝ) ∧
      50 < L.val ∧ GeometryConditions L p ∧ projectPoint L (integerPoint v) = cellCenter L w ∧
      ∀ (s : Time) (i : Fin N) (j : Fin 3), |x s i j-integerCenter v j| < L.val/4
def ProjectionDiameterStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (x : ContainerPath N) (i : Fin N) (a b : Time),
    liftedDiameter L a b (particlePath N L (projectedPath N L x) i) =
      euclideanDiameter a b (containerParticlePath N x i)
def ContainerCertificateProjectionStatement : Prop :=
  ∀ (N K : ℕ) (L : Length) (p : Parameters), GeometryConditions L p → 50 < L.val →
    ∀ (v : Fin 3 → ℤ) (w : Fin 3 → Fin K),
    projectPoint L (integerPoint v) = cellCenter L w →
    ∀ x : ContainerPath N,
    (∀ (s : Time) (i : Fin N) (j : Fin 3), |x s i j-integerCenter v j| < L.val/4) →
    (∀ (i : Fin N) (a b : Time),
      liftedDiameter L a b (particlePath N L (projectedPath N L x) i) =
        euclideanDiameter a b (containerParticlePath N x i)) →
    (containerCertificate p v x ↔ certificate L p w (projectedPath N L x)) ∧
    eligibleLabels L p w (projectedPath N L x) = containerEligibleLabels p v x ∧
    starts L (cellCenter L w) ((projectedPath N L x) zeroTime) =
      containerStarts (integerCenter v) (x zeroTime)
def ContainerUsefulProjectionStatement : Prop :=
  ∀ (N K : ℕ) (L : Length) (p : Parameters), GeometryConditions L p → 50 < L.val →
    ∀ (v : Fin 3 → ℤ) (w : Fin 3 → Fin K),
    projectPoint L (integerPoint v) = cellCenter L w →
    ∀ x : ContainerPath N,
    eligibleLabels L p w (projectedPath N L x) = containerEligibleLabels p v x →
    usefulLabels L p w (integerPoint v) (projectedPath N L x) ⊆ containerUsefulLabels p v x
def ContainerProjectionStatement : Prop :=
  ∀ (N : ℕ) (p : Parameters), ContainerParametersReady p →
    ∀ (v : Fin 3 → ℤ) (x : ContainerPath N),
    ∃ (K : ℕ) (L : Length) (w : Fin 3 → Fin K), 50 < L.val ∧
      GeometryConditions L p ∧ projectPoint L (integerPoint v) = cellCenter L w ∧
      (containerCertificate p v x ↔ certificate L p w (projectedPath N L x)) ∧
      eligibleLabels L p w (projectedPath N L x) = containerEligibleLabels p v x ∧
      starts L (cellCenter L w) ((projectedPath N L x) zeroTime) =
        containerStarts (integerCenter v) (x zeroTime) ∧
      usefulLabels L p w (integerPoint v) (projectedPath N L x) ⊆ containerUsefulLabels p v x
def ContainerWallSurvivalStatement : Prop :=
  ∀ (U : Set R3) (R : ℝ) (v : Fin 3 → ℤ), 12 < R → interior U R v →
    ∀ (p : Parameters) (f : Curve), f ∈ trialCutoff p (integerPoint v) →
      ∀ s : Time, euclideanPoint (f s) ∈ U
def containerUsefulConclusion {N : ℕ} (p : Parameters) (v : Fin 3 → ℤ)
    (x : ContainerPath N) : Prop :=
  p.ell*p.D/2 ≤ ((containerEligibleLabels p v x).card : ℝ) ∧
  (9/10:ℝ)*((containerEligibleLabels p v x).card : ℝ) ≤ ((containerUsefulLabels p v x).card : ℝ) ∧
  9*p.ell*p.D/20 ≤ ((containerUsefulLabels p v x).card : ℝ) ∧
  ((containerStarts (integerCenter v) (x zeroTime)).card : ℝ) ≤ p.H*p.D
def ContainerUsefulLabelsStatement : Prop :=
  ∀ ell b Alo A H C : ℝ, 0 < ell → 0 < b → 0 < Alo → 0 < A → 0 < H →
    regularityThreshold ≤ C →
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D α : ℝ, D₀ ≤ D → Alo ≤ α → α ≤ A →
    ∀ (N : ℕ) [Nontrivial (Fin N)] (theta : ℝ), theta ≤ ell/6 →
    let p : Parameters := ⟨D, α, t, b, C, ell, theta, H⟩
    ∀ (v : Fin 3 → ℤ) (x : ContainerPath N), containerCertificate p v x →
      containerUsefulConclusion p v x

end SFLean.Full.ThermalLocal
