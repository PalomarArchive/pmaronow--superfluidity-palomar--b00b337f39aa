module

public import SFLean.Full.Defs.Paths.BridgeNodes

@[expose] public section

/-! The paper's fixed Borel area version and its bridge estimates, P:1301–1326. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Defs.Paths

def singleBridge (β : Duration) (x y : R3) : Measure C(Time, R3) :=
  (normalizedEuclideanBridge 1 β (fun _ => x) (fun _ => y)).map
    (fun z => containerParticlePath 1 z 0)
def midpointTime (m k : ℕ) : Time := meshTime (m+1) (2*k+1)
def midpointResidual (m : ℕ) (x : C(Time, R3)) (k : Fin (2^m)) : R3 :=
  x (midpointTime m k.val) - (1/2 : ℝ) • (x (meshTime m k.val) + x (meshTime m (k.val+1)))
def dyadicVertices (m : ℕ) (x : C(Time, R3)) (k : Fin (2^m+1)) : R3 :=
  x (meshTime m k.val)
def midpointNoiseLaw (β : Duration) (m : ℕ) : Measure (Fin (2^m) → R3) :=
  Measure.pi (fun _ =>
    (Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0
      (Real.toNNReal (β.val / (2 * (2 : ℝ)^m))))).map (WithLp.toLp 2))
def AreaBorelStatement : Prop :=
  ∀ x₀ : R3, Measurable (singleArea x₀) ∧
    MeasurableSet {x : C(Time, R3) | ∃ v,
      Tendsto (fun m => singleLeftSum m x₀ x) atTop (𝓝 v)}
/-- Given the coarse vertices, midpoint residuals are independent Gaussians of covariance h/2. -/
def AreaMidpointStatement : Prop :=
  ∀ (β : Duration) (x y : R3) (m : ℕ),
    (singleBridge β x y).map (fun z => (dyadicVertices m z, midpointResidual m z)) =
      ((singleBridge β x y).map (dyadicVertices m)).prod (midpointNoiseLaw β m)
def AreaIncrementIdentityStatement : Prop :=
  ∀ (m : ℕ) (x₀ : R3) (x : C(Time, R3)),
    singleLeftSum (m+1) x₀ x - singleLeftSum m x₀ x =
      (1/2 : ℝ) • ∑ k : Fin (2^m), cross3 (midpointResidual m x k)
        (x (meshTime m (k.val+1)) - x (meshTime m k.val))
def AreaIncrementBoundStatement : Prop :=
  AreaMidpointStatement → AreaIncrementIdentityStatement →
  ∀ (β : Duration) (R : ℝ), 0 < R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x y x₀ : R3), ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x₀‖ ≤ R → ∀ m : ℕ,
      (∫⁻ z, ENNReal.ofReal (‖singleLeftSum (m+1) x₀ z - singleLeftSum m x₀ z‖ ^ 2)
        ∂singleBridge β x y) ≤ ENNReal.ofReal (C * (1/2 : ℝ)^m)
def AreaConvergenceStatement : Prop :=
  AreaBorelStatement → AreaMidpointStatement → AreaIncrementIdentityStatement →
  AreaIncrementBoundStatement →
  ∀ (β : Duration) (x y x₀ : R3),
    (∀ᵐ z ∂singleBridge β x y,
      Tendsto (fun m => singleLeftSum m x₀ z) atTop (𝓝 (singleArea x₀ z))) ∧
    Tendsto (fun m => eLpNorm (fun z => singleLeftSum m x₀ z - singleArea x₀ z)
      2 (singleBridge β x y)) atTop (𝓝 0)
def AreaEndpointBoundStatement : Prop :=
  AreaBorelStatement → AreaMidpointStatement → AreaIncrementIdentityStatement →
  AreaIncrementBoundStatement → AreaConvergenceStatement →
  ∀ (β : Duration) (R : ℝ), 0 < R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x y x₀ : R3), ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x₀‖ ≤ R →
      MemLp (singleArea x₀) 2 (singleBridge β x y) ∧
      (∫⁻ z, ENNReal.ofReal (‖singleArea x₀ z‖ ^ 2) ∂singleBridge β x y) ≤ ENNReal.ofReal C
def ContainerNormalizerStatement : Prop :=
  DomainMeasurableStatement → BridgeSmallBallStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration),
    1 ≤ N → 0 < a → IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
    (containerAllowed N L a Ω).Nonempty →
    containerPartition N L a Ω β ≠ 0 ∧ containerPartition N L a Ω β ≠ ⊤
def ContainerAreaStatement : Prop :=
  AreaBorelStatement → AreaMidpointStatement → AreaIncrementIdentityStatement →
  AreaIncrementBoundStatement → AreaConvergenceStatement → AreaEndpointBoundStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration) (x₀ : R3),
    1 ≤ N → 0 < a → IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
    (containerAllowed N L a Ω).Nonempty →
    containerPartition N L a Ω β ≠ 0 → containerPartition N L a Ω β ≠ ⊤ →
    Measurable (area N x₀) ∧ MemLp (area N x₀) 2 (containerBose N L a Ω β) ∧
    ∀ᵐ s ∂containerBose N L a Ω β, ∀ x₀' : R3, area N x₀ s = area N x₀' s

end SFLean.Full.Defs.Paths
