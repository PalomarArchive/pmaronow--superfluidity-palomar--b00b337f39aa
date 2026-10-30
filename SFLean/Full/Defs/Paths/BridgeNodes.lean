module

public import SFLean.Full.Defs.Paths.Observables
public import Mathlib.Probability.HasLaw

@[expose] public section

/-! Closed proof obligations for the concrete Gaussian construction and its kernels.
Each dependency is an explicit argument to a statement, rather than model data.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Defs.Paths

def GaussianSeriesStatement : Prop :=
  Measurable wienerPath ∧ (∀ᵐ ω ∂noiseLaw, Summable (fun n => level n ω)) ∧
  (∀ ω, wienerPath ω zeroTime = 0 ∧ wienerPath ω oneTime = ω (.inl ()))
def BridgeProjectionStatement : Prop :=
  ∀ (n : ℕ) (t : Fin n → Time) (c : Fin n → ℝ),
    ProbabilityTheory.HasLaw (fun ω => ∑ i, c i * bridge ω (t i))
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal
        (∑ i, ∑ j, c i * c j * (min (t i).val (t j).val - (t i).val * (t j).val)))) noiseLaw
def BridgeCovarianceStatement : Prop :=
  ∀ u v : Time, MemLp (fun ω => bridge ω u) 2 noiseLaw ∧
    (∫ ω, bridge ω u ∂noiseLaw) = 0 ∧
    ProbabilityTheory.covariance (fun ω => bridge ω u) (fun ω => bridge ω v) noiseLaw =
      min u.val v.val - u.val * v.val
def EuclideanEndpointStatement : Prop :=
  ∀ (N : ℕ) (β : Duration) (X Y : Start N),
    IsProbabilityMeasure (normalizedEuclideanBridge N β X Y) ∧
    (∀ᵐ x ∂normalizedEuclideanBridge N β X Y, x zeroTime = X ∧ x oneTime = Y)
def EuclideanKernelMeasurableStatement : Prop :=
  ∀ (N : ℕ) (β : Duration),
    Measurable (fun p : Start N × Start N => euclideanBridge N β p.1 p.2)
def BridgeSmallBallStatement : Prop :=
  ∀ (N : ℕ) (β : Duration) (X : Start N) (ε : ℝ), 0 < ε →
    0 < normalizedEuclideanBridge N β X X {x | ∀ t : Time, ∀ i, ‖x t i - X i‖ < ε}
def GaussianLatticeBoundStatement : Prop :=
  ∀ (L : Length) (β : Duration), ∃ C : ℝ, 0 < C ∧ ∀ z : R3,
    (∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity β (z + L.val • integerVector k))) ≤
      ENNReal.ofReal C
def BridgeRepresentativeStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (β : Duration) (X Y X' Y' : Start N),
    projectConfiguration N L X = projectConfiguration N L X' →
    projectConfiguration N L Y = projectConfiguration N L Y' →
    torusBridge N L β X Y = torusBridge N L β X' Y'
def DomainMeasurableStatement : Prop :=
  (∀ (N : ℕ) (L : Length) (a : ℝ), IsOpen (allowed N L a) ∧
    IsOpen (survives N L a)) ∧
  (∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3), IsOpen Ω →
    IsOpen (containerAllowed N L a Ω) ∧ IsOpen (containerSurvives N L a Ω))
def LiftExistsStatement : Prop :=
  ∀ (L : Length) (x : C(Time, Torus L)), ∃ z : C(Time, R3), isLift L x z
def LiftDisplacementUniqueStatement : Prop :=
  ∀ (L : Length) (x : C(Time, Torus L)) (z z' : C(Time, R3)),
    isLift L x z → isLift L x z' → z oneTime - z zeroTime = z' oneTime - z' zeroTime
def LiftDisplacementMeasurableStatement : Prop :=
  ∀ L : Length, Measurable (displacement L)
def WindingSectorStatement : Prop :=
  LiftExistsStatement → LiftDisplacementUniqueStatement → EuclideanEndpointStatement →
  ∀ (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (k : Sector N),
    ∀ᵐ s ∂sectorLaw N L β π k, winding N L s = ∑ i, integerVector (k i)
def WindingIntegerStatement : Prop :=
  WindingSectorStatement → LiftExistsStatement → LiftDisplacementUniqueStatement →
  EuclideanEndpointStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration),
    ∀ᵐ s ∂bose N L a β, ∃ k : Fin 3 → ℤ, winding N L s = integerVector k

def addDuration (β γ : Duration) : Duration := ⟨β.val + γ.val, add_pos β.property γ.property⟩
def halfDuration (β : Duration) : Duration := ⟨β.val / 2, div_pos β.property (by norm_num)⟩
def prefixTime (β γ : Duration) (u : Time) : Time :=
  ⟨β.val / (β.val + γ.val) * u.val,
    mul_nonneg (div_nonneg β.property.le (add_pos β.property γ.property).le) u.property.1,
    (mul_le_of_le_one_right (div_nonneg β.property.le (add_pos β.property γ.property).le) u.property.2).trans
      ((div_le_one (add_pos β.property γ.property)).2 (by linarith [γ.property]))⟩
def suffixTime (β γ : Duration) (u : Time) : Time :=
  ⟨(β.val + γ.val * u.val) / (β.val + γ.val),
    div_nonneg (add_nonneg β.property.le (mul_nonneg γ.property.le u.property.1))
      (add_pos β.property γ.property).le,
    (div_le_one (add_pos β.property γ.property)).2
      (by nlinarith [u.property.2, γ.property])⟩
def splitEuclidean (N : ℕ) (β γ : Duration) (x : ContainerPath N) :
    Start N × (ContainerPath N × ContainerPath N) :=
  (x (prefixTime β γ oneTime),
    ⟨fun u => x (prefixTime β γ u), by unfold prefixTime; fun_prop⟩,
    ⟨fun u => x (suffixTime β γ u), by unfold suffixTime; fun_prop⟩)
/-- Arbitrary-time bridge splitting; the intermediate position is integrated explicitly. -/
def EuclideanBridgeSplitStatement : Prop :=
  ∀ (N : ℕ) (β γ : Duration) (X Z : Start N),
    (euclideanBridge N (addDuration β γ) X Z).map (splitEuclidean N β γ) =
      (configurationLebesgue N).bind (fun Y =>
        ((euclideanBridge N β X Y).prod (euclideanBridge N γ Y Z)).map
          (fun p => (Y, p.1, p.2)))
def TorusKilledSymmetryStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (X Y : Configuration N L),
    killedKernel N L a β X Y = killedKernel N L a β Y X ∧
    ∀ π : Equiv.Perm (Fin N),
      killedKernel N L a β (fun i => X (π i)) (fun i => Y (π i)) = killedKernel N L a β X Y
def TorusKilledSplitStatement : Prop :=
  EuclideanKernelMeasurableStatement → EuclideanBridgeSplitStatement →
  BridgeRepresentativeStatement → DomainMeasurableStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β γ : Duration) (X Z : Configuration N L),
    X ∈ allowed N L a → Z ∈ allowed N L a →
    (∫⁻ Y in allowed N L a, killedKernel N L a β X Y * killedKernel N L a γ Y Z
      ∂torusLebesgue N L) = killedKernel N L a (addDuration β γ) X Z

end SFLean.Full.Defs.Paths
