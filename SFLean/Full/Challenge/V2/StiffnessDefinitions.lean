module

public import SFLean.Full.Challenge.V2.StiffnessOperators

@[expose] public section

/-! Definition companion of the independent comparison entry.
Gaussian-series construction: openai/math@1581d4cb, Apache-2.0. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Challenge.V2.Stiffness

namespace Thermal
open SFLean.Full.Challenge.V2.Stiffness.Paths
open SFLean.Full.Challenge.V2.Stiffness.Paths
structure Parameters where
  D : ℝ
  α : ℝ
  t : ℝ
  b : ℝ
  Creg : ℝ
  ell : ℝ
  theta : ℝ
  H : ℝ
def radius (p : Parameters) : ℝ := p.α / p.D
def closeScale (p : Parameters) : ℝ := p.b * p.D ^ (-(1/3) : ℝ)
def oscillationBound (p : Parameters) : ℝ := p.D ^ (1/12 : ℝ)
def endpointScale (p : Parameters) : ℝ := closeScale p / 8
def endpointDuration (p : Parameters) : ℝ := p.D⁻¹
def halfMesh (p : Parameters) : ℕ := ⌈p.t / radius p ^ 2⌉₊
def meshCount (p : Parameters) : ℕ := halfMesh p + halfMesh p
def meshDuration (p : Parameters) : ℝ := p.t / (halfMesh p : ℝ)
def clampTime (a : ℝ) : Time :=
  ⟨min 1 (max 0 a), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
def endpointTime (p : Parameters) : Time := clampTime (p.D⁻¹ / (2 * p.t))
def legEndpointTime (p : Parameters) : Time := clampTime (p.D⁻¹ / p.t)
def reverse (a : Time) : Time := ⟨1-a.val, by constructor <;> linarith [a.property.1, a.property.2]⟩
def interval (a b s : Time) : Time :=
  ⟨(1-s.val)*a.val+s.val*b.val, by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) a.property.1)
        (mul_nonneg s.property.1 b.property.1)
    · nlinarith [a.property.1, a.property.2, b.property.1, b.property.2,
        s.property.1, s.property.2]⟩
def meshTime {q : ℕ} (j : Fin q) (s : Time) : Time :=
  ⟨((j:ℝ)+s.val)/(q:ℝ), by
    have hq : (0:ℝ) < q := by exact_mod_cast j.pos
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) s.property.1) hq.le,
      (div_le_one hq).mpr ?_⟩
    have hj : (j:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast j.isLt
    linarith [s.property.2]⟩
def meshLift {q : ℕ} (j : Fin q) (z : C(Time, R3)) : C(Time, R3) :=
  ⟨fun s => z (meshTime j s), by unfold meshTime; fun_prop⟩
def euclideanDiameterMap (a b : Time) (z : C(Time, R3)) : C(Time × Time, ℝ) :=
  ⟨fun s => Real.sqrt (∑ c : Fin 3,
    (z (interval a b s.1) c - z (interval a b s.2) c)^2), by
      unfold interval
      fun_prop⟩
def euclideanDiameter (a b : Time) (z : C(Time, R3)) : ℝ :=
  ‖euclideanDiameterMap a b z‖
def liftedDiameter (L : Length) (a b : Time) (x : C(Time, Torus L)) : ℝ :=
  euclideanDiameter a b (liftedPath L x)
def regularLift (p : Parameters) (z : C(Time, R3)) : Prop :=
  (∀ j : Fin (meshCount p),
    euclideanDiameter zeroTime oneTime (meshLift j z) / radius p ≤ oscillationBound p) ∧
  ((meshCount p : ℝ)⁻¹ * ∑ j : Fin (meshCount p),
    (1 + euclideanDiameter zeroTime oneTime (meshLift j z) / radius p)^3 ≤ p.Creg) ∧
  euclideanDiameter zeroTime (endpointTime p) z ≤ endpointScale p ∧
  euclideanDiameter (reverse (endpointTime p)) oneTime z ≤ endpointScale p
def meshOscillation (L : Length) (p : Parameters) (x : C(Time, Torus L))
    (j : Fin (meshCount p)) : ℝ :=
  euclideanDiameter zeroTime oneTime (meshLift j (liftedPath L x)) / radius p
def regular (L : Length) (p : Parameters) (x : C(Time, Torus L)) : Prop :=
  (∀ j, meshOscillation L p x j ≤ oscillationBound p) ∧
  ((meshCount p : ℝ)⁻¹ * ∑ j, (1 + meshOscillation L p x j)^3 ≤ p.Creg) ∧
  liftedDiameter L zeroTime (endpointTime p) x ≤ endpointScale p ∧
  liftedDiameter L (reverse (endpointTime p)) oneTime x ≤ endpointScale p
def cellCenter {K : ℕ} (L : Length) (v : Fin 3 → Fin K) : Torus L :=
  fun c => ((v c : ℝ) : AddCircle L.val)
def cell (L : Length) (c : Torus L) : Set (Torus L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  exact {x | ∀ j, ((AddCircle.equivIco L.val (-L.val/2)) (x j-c j)).val ∈ Ico (-1/2:ℝ) (1/2)}
def starts {N : ℕ} (L : Length) (c : Torus L) (X : Configuration N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => X i ∈ cell L c)
def closeLabels {N : ℕ} (L : Length) (s : ℝ) (c : Torus L)
    (X : Configuration N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => torusDistance L (X i) c ≤ 5 ∧
    ∃ j : Fin N, j ≠ i ∧ torusDistance L (X i) (X j) ≤ s)
/-- Closed radius-12 visits, the version covered by P:4504. -/
def visits {N : ℕ} (L : Length) (c : Torus L) (i : Fin N)
    (x : ConfigurationPath N L) : Prop := ∃ s : Time, torusDistance L (x s i) c ≤ 12
def visitors {N : ℕ} (L : Length) (c : Torus L)
    (x : ConfigurationPath N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => visits L c i x)
def longVisitors {N : ℕ} (L : Length) (c : Torus L)
    (x : ConfigurationPath N L) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => visits L c i x ∧
    1 < liftedDiameter L zeroTime oneTime (particlePath N L x i))
def certificate {N K : ℕ} (L : Length) (p : Parameters) (v : Fin 3 → Fin K)
    (x : ConfigurationPath N L) : Prop :=
  p.ell*p.D ≤ ((starts L (cellCenter L v) (x zeroTime)).card : ℝ) ∧
  ((closeLabels L (closeScale p) (cellCenter L v) (x zeroTime)).card : ℝ) < p.theta*p.D ∧
  ((closeLabels L (closeScale p) (cellCenter L v) (x oneTime)).card : ℝ) < p.theta*p.D ∧
  ((visitors L (cellCenter L v) x).card : ℝ) ≤ p.H*p.D ∧
  (∀ i, visits L (cellCenter L v) i x → regular L p (particlePath N L x i)) ∧
  ((longVisitors L (cellCenter L v) x).card : ℝ) < p.theta*p.D
open SFLean.Full.Challenge.V2.Stiffness.Paths
def wienerSize (ω : Direction 1 → Noise) : ℝ := ∑ j : Fin 3, ‖wienerPath (ω (0,j))‖
def cubicWienerMean : ℝ :=
  ∫ ω, (1 + 12 * wienerSize ω)^3 ∂independentNoise 1
def meanCost : ℝ := (Real.exp 1 - 1) * cubicWienerMean
def regularityThreshold : ℝ := 64 * (meanCost + 1)
def SpatialConstants (α₀ ell theta b Creg : ℝ) : Prop :=
  2 ≤ α₀ ∧ 0 < ell ∧ ell ≤ 1 ∧ 0 < theta ∧ 3*theta < ell/2 ∧
  0 < b ∧ b < 1 ∧ regularityThreshold ≤ Creg
end Thermal
open Paths
structure SpatialData where
  alpha0 : ℝ
  ell : ℝ
  theta : ℝ
  b : ℝ
  Creg : ℝ
def NumericalLocalConditions (s : SpatialData) : Prop :=
  Thermal.SpatialConstants s.alpha0 s.ell s.theta s.b s.Creg
def localParameters (s : SpatialData) (H D α t : ℝ) : Thermal.Parameters :=
  ⟨D, α, t, s.b, s.Creg, s.ell, s.theta, H⟩
def densityScale (alpha0 a ρ : ℝ) : ℝ :=
  alpha0 ^ (3/2 : ℝ) * (ρ*a^3) ^ (-(1/2) : ℝ)
def temperatureThreshold (alpha0 a ρ : ℝ) : ℝ :=
  ρ*a / (16 * Real.log (densityScale alpha0 a ρ))
def betaOf (T : Operators.Temperature) : Duration := ⟨T.val⁻¹, inv_pos.mpr T.property⟩
def integerLength (K : ℕ) (hK : 0 < K) : Length := ⟨K, by exact_mod_cast hK⟩
def twice (t : Duration) : Duration := ⟨2*t.val, by linarith [t.property]⟩
def remainderTime (β t : Duration) (h : 2*t.val < β.val) : Duration :=
  ⟨β.val-2*t.val, sub_pos.mpr h⟩
/-- The path marginal of (8.3), including the symmetric complementary-time kernel. -/
def torusSlab (N : ℕ) (L : Length) (a : ℝ) (β t : Duration)
    (h : 2*t.val < β.val) : Measure (ConfigurationPath N L) :=
  (Paths.partition N L a β)⁻¹ • (torusLebesgue N L).bind (fun X =>
    (torusLebesgue N L).bind (fun Y =>
      symmetrizedKernel N L a (remainderTime β t h) Y X •
        (torusBridge N L (twice t) (Paths.representative N L X)
          (Paths.representative N L Y)).restrict (survives N L a)))
def containerKernel (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration)
    (X Y : Start N) : ℝ≥0∞ :=
  euclideanBridge N β X Y (containerSurvives N L a Ω)
def containerSymmetricKernel (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration)
    (X Y : Start N) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin N),
    containerKernel N L a Ω β X (fun i => Y (π i))
def containerSlab (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β t : Duration)
    (h : 2*t.val < β.val) : Measure (ContainerPath N) :=
  (Paths.containerPartition N L a Ω β)⁻¹ • (configurationLebesgue N).bind (fun X =>
    (configurationLebesgue N).bind (fun Y =>
      containerSymmetricKernel N L a Ω (remainderTime β t h) Y X •
        (euclideanBridge N (twice t) X Y).restrict (containerSurvives N L a Ω)))
def LiminfGe (u : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ b < c, ∀ᶠ k in atTop, b < u k
def shapeMass (Ω : Set R3) : ℝ≥0∞ := euclideanLebesgue Ω
def shapeVolume (Ω : Set R3) : ℝ := (shapeMass Ω).toReal
def BulkCutoff (Ω : Set R3) (g : R3 → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
  (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ Integrable (fun x => g x ^ 2) euclideanLebesgue ∧
  Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2) euclideanLebesgue ∧
  0 < ∫ x, g x ^ 2 ∂euclideanLebesgue ∧
  shapeVolume Ω / 2 ≤ ∫ x, g x ^ 2 ∂euclideanLebesgue
def cutoffEnergy (g : R3 → ℝ) : ℝ :=
  (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂euclideanLebesgue) /
    (∫ x, g x ^ 2 ∂euclideanLebesgue)
/-- Infimum over ordinary smooth bulk cutoffs, with one unit of slack.
This is a sufficient rotation-invariant bound for a cutoff chosen in P:4513;
it is not an equality with the threshold of an arbitrary chosen cutoff. -/
def shapeScale (Ω : Set R3) : ℝ :=
  max 1 (max (shapeVolume Ω ^ (-(1/3) : ℝ))
    (Real.sqrt (sInf {e | ∃ g, BulkCutoff Ω g ∧ e = cutoffEnergy g} + 1)))
def interior (Ω : Set R3) (L : Length) (v : Fin 3 → ℤ) : Prop :=
  integerVector v ∈ dilatedContainer Ω L ∧
    ∀ y, y ∉ dilatedContainer Ω L → 64 ≤ dist (integerVector v) y
def containerCell (v : Fin 3 → ℤ) : Set R3 :=
  {x | ∀ c, x c - (v c : ℝ) ∈ Ico (-1/2 : ℝ) (1/2)}
def containerStarts {N : ℕ} (v : Fin 3 → ℤ) (X : Start N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => X i ∈ containerCell v)
def containerClose {N : ℕ} (s0 : ℝ) (v : Fin 3 → ℤ) (X : Start N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => dist (X i) (integerVector v) ≤ 5 ∧
    ∃ j, j ≠ i ∧ dist (X i) (X j) ≤ s0)
/-- Closed radius-12 visits, with no open/closed event equality asserted. -/
def containerVisits {N : ℕ} (v : Fin 3 → ℤ) (x : ContainerPath N) (i : Fin N) : Prop :=
  ∃ s : Time, dist (x s i) (integerVector v) ≤ 12
def containerVisitors {N : ℕ} (v : Fin 3 → ℤ) (x : ContainerPath N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (containerVisits v x)
def containerLongVisitors {N : ℕ} (v : Fin 3 → ℤ) (x : ContainerPath N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => containerVisits v x i ∧
    1 < Thermal.euclideanDiameter zeroTime oneTime (containerParticlePath N x i))
/-- The six tests, with Euclidean diameters and closed radius-12 visits. -/
def containerCertificate {N : ℕ} (p : Thermal.Parameters) (v : Fin 3 → ℤ)
    (x : ContainerPath N) : Prop :=
  p.ell*p.D ≤ ((containerStarts v (x zeroTime)).card : ℝ) ∧
  ((containerClose (Thermal.closeScale p) v (x zeroTime)).card : ℝ) < p.theta*p.D ∧
  ((containerClose (Thermal.closeScale p) v (x oneTime)).card : ℝ) < p.theta*p.D ∧
  ((containerVisitors v x).card : ℝ) ≤ p.H*p.D ∧
  (∀ i, containerVisits v x i → Thermal.regularLift p (containerParticlePath N x i)) ∧
  ((containerLongVisitors v x).card : ℝ) < p.theta*p.D
def TorusJointAt (s : SpatialData) (p H : ℝ) (t : Duration) (D0 : ℝ) : Prop :=
  ∀ (K : ℕ) (hK : 0 < K), 100 ≤ K → ∀ N : ℕ, 0 < N →
    let D := (N : ℝ)/(K : ℝ)^3
    ∀ α : ℝ, s.alpha0/2 ≤ α → α ≤ 2*s.alpha0 →
    ∀ T : Operators.Temperature, T.val ≤ (s.alpha0/16)/Real.log D →
    D0 ≤ D → ∀ h : 2*t.val < T.val⁻¹, ∀ A : Finset (Fin 3 → Fin K),
      torusSlab N (integerLength K hK) (α/D) (betaOf T) t h
        {x | ∀ v ∈ A, ¬Thermal.certificate (integerLength K hK)
          (localParameters s H D α t.val) v x} ≤ ENNReal.ofReal (p ^ A.card)
def ContainerJointAt (s : SpatialData) (p H : ℝ) (t : Duration) (D0 : ℝ) : Prop :=
  ∀ Ω : Set R3, IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω →
    ∀ (K : ℕ) (hK : 0 < K), shapeScale Ω ≤ (K : ℝ) → ∀ N : ℕ, 0 < N →
    let D := (N : ℝ)/((K : ℝ)^3*shapeVolume Ω)
    ∀ α : ℝ, s.alpha0/2 ≤ α → α ≤ 2*s.alpha0 →
    ∀ T : Operators.Temperature, T.val ≤ (s.alpha0/16)/Real.log D →
    D0 ≤ D → ∀ h : 2*t.val < T.val⁻¹, ∀ A : Finset (Fin 3 → ℤ),
      (∀ v ∈ A, interior Ω (integerLength K hK) v) →
      containerSlab N (integerLength K hK) (α/D) Ω (betaOf T) t h
        {x | ∀ v ∈ A, ¬containerCertificate (localParameters s H D α t.val) v x} ≤
          ENNReal.ofReal (p ^ A.card)
def TorusJointSupply (s : SpatialData) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ H : ℝ, 0 < H ∧ ∃ tbar : ℝ, 0 < tbar ∧ tbar ≤ 1 ∧
    ∀ t : Duration, t.val ≤ tbar → ∃ D0 : ℝ, 2 < D0 ∧ TorusJointAt s p H t D0
def ContainerJointSupply (s : SpatialData) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ H : ℝ, 0 < H ∧ ∃ tbar : ℝ, 0 < tbar ∧ tbar ≤ 1 ∧
    ∀ t : Duration, t.val ≤ tbar → ∃ D0 : ℝ, 2 < D0 ∧ ContainerJointAt s p H t D0
def CommonThermalSupplyStatement : Prop :=
  ∃ s : SpatialData, NumericalLocalConditions s ∧ TorusJointSupply s ∧ ContainerJointSupply s
def fluid (N : ℕ) (L : Length) (a : ℝ) (T : Operators.Temperature) : ℝ :=
  L.val^2 / (2*(N : ℝ)) * deriv (deriv (Operators.torusFreeEnergy N L a T)) 0
def TorusMeaning (N : ℕ) (L : Length) (a : ℝ) (T : Operators.Temperature) : Prop :=
  0 < N ∧ (allowed N L a).Nonempty ∧
  0 < Paths.partition N L a (betaOf T) ∧ Paths.partition N L a (betaOf T) ≠ ⊤ ∧
  IsProbabilityMeasure (bose N L a (betaOf T)) ∧
  MemLp (winding N L) 2 (bose N L a (betaOf T)) ∧
  (∀ θ, 0 < Operators.torusPartition N L a T (Operators.axialTwist θ) ∧
    Operators.torusPartition N L a T (Operators.axialTwist θ) ≠ ⊤) ∧
  ContDiff ℝ 2 (Operators.torusFreeEnergy N L a T)
def StiffnessAsymptoticStatement (alpha0 c0 c1 : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ*a^3 ≤ c0 →
    ∀ T : Operators.Temperature, T.val < temperatureThreshold alpha0 a ρ →
    ∀ (N : ℕ → ℕ) (L : ℕ → Length), (∀ k, 0 < N k) →
      Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
      Tendsto (fun k => (N k : ℝ)/(L k).val^3) atTop (𝓝 ρ) →
      (∀ᶠ k in atTop, TorusMeaning (N k) (L k) a T) ∧
      LiminfGe (fun k => fluid (N k) (L k) a T) (c1*(ρ*a^3)^(3/8 : ℝ))
/-- One size threshold precedes L, N and the whole closed temperature interval. -/
def StiffnessUniformStatement (alpha0 c0 c1 : ℝ) : Prop :=
  ∀ a ρ1 ρ2 : ℝ, 0 < a → 0 < ρ1 → ρ1 ≤ ρ2 → ρ2*a^3 ≤ 2*c0 →
    ∃ L0 : ℝ, 0 < L0 ∧ ∀ L : Length, L0 ≤ L.val → ∀ N : ℕ, 0 < N →
      let ρL := (N : ℝ)/L.val^3
      ρ1 ≤ ρL → ρL ≤ ρ2 → ∀ T : Operators.Temperature,
      T.val ≤ temperatureThreshold alpha0 a ρL →
      TorusMeaning N L a T ∧ c1*(ρL*a^3)^(3/8 : ℝ) ≤ fluid N L a T
def scaledWinding (N : ℕ) (L : Length) (T : Operators.Temperature) (ρ : ℝ)
    (x : Sample N L) : R3 := (Real.sqrt (T.val⁻¹*ρ*L.val))⁻¹ • winding N L x
def scaledWindingLaw (N : ℕ) (L : Length) (a : ℝ) (T : Operators.Temperature)
    (ρ : ℝ) : Measure R3 := (bose N L a (betaOf T)).map (scaledWinding N L T ρ)
/-- Upper clauses retain the wider scope, without a size-limit condition. -/
def ScaledMGFStatement : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ∀ T : Operators.Temperature,
    ∀ (N : ℕ) (L : Length), 0 < N → (allowed N L a).Nonempty → ∀ u : R3,
      Integrable (fun x => Real.exp (inner ℝ u (scaledWinding N L T ρ x)))
        (bose N L a (betaOf T)) ∧
      (∫ x, Real.exp (inner ℝ u (scaledWinding N L T ρ x)) ∂bose N L a (betaOf T)) ≤
        Real.exp ((N : ℝ)*‖u‖^2/(ρ*L.val^3))
def UniformWindingMomentsStatement : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ∀ T : Operators.Temperature,
    ∀ (N : ℕ → ℕ) (L : ℕ → Length), (∀ k, 0 < N k) →
      (∀ k, (allowed (N k) (L k) a).Nonempty) →
      Tendsto (fun k => (N k : ℝ)/(L k).val^3) atTop (𝓝 ρ) →
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
        Integrable (fun x => ‖scaledWinding (N k) (L k) T ρ x‖^p)
          (bose (N k) (L k) a (betaOf T)) ∧
        (∫ x, ‖scaledWinding (N k) (L k) T ρ x‖^p ∂bose (N k) (L k) a (betaOf T)) ≤ C
/-- Weak convergence against all bounded continuous real test functions. -/
def WeakConverges (μ : ℕ → Measure R3) (ν : Measure R3) : Prop :=
  ∀ f : BoundedContinuousFunction R3 ℝ,
    (∀ k, Integrable f (μ k)) ∧ Integrable f ν ∧
    Tendsto (fun k => ∫ x, f x ∂μ k) atTop (𝓝 (∫ x, f x ∂ν))
/-- Corollary 1.4 V2/F004: the lower covariance uses thermodynamic sequences;
the independent upper clauses retain density-only scope. -/
def WindingLimitStatement (alpha0 c0 c1 : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ*a^3 ≤ c0 →
    ∀ T : Operators.Temperature, T.val < temperatureThreshold alpha0 a ρ →
    ∀ (N : ℕ → ℕ) (L : ℕ → Length), (∀ k, 0 < N k) →
      Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
      Tendsto (fun k => (N k : ℝ)/(L k).val^3) atTop (𝓝 ρ) →
      ∀ j : ℕ → ℕ, StrictMono j → ∀ ν : Measure R3, IsProbabilityMeasure ν →
        WeakConverges (fun k => scaledWindingLaw (N (j k)) (L (j k)) a T ρ) ν →
        Integrable (fun x : R3 => x) ν ∧ MemLp (fun x : R3 => x) 2 ν ∧
        (∫ x : R3, x ∂ν) = 0 ∧ ∀ u : R3,
          2*c1*(ρ*a^3)^(3/8 : ℝ)*‖u‖^2 ≤ rayleigh (covariance ν (fun x => x)) u ∧
          rayleigh (covariance ν (fun x => x)) u ≤ 2*‖u‖^2
def StiffnessPackageStatement (alpha0 : ℝ) : Prop :=
  ∃ c0 c1 : ℝ, 0 < c0 ∧ 0 < c1 ∧ 2*c0 < alpha0^3 ∧
    StiffnessAsymptoticStatement alpha0 c0 c1 ∧ StiffnessUniformStatement alpha0 c0 c1 ∧
    ScaledMGFStatement ∧ UniformWindingMomentsStatement ∧ WindingLimitStatement alpha0 c0 c1
def StiffnessChallengeStatement : Prop :=
  ∀ s : SpatialData, NumericalLocalConditions s → TorusJointSupply s →
    StiffnessPackageStatement s.alpha0
def TorusThermalSupplyStatement : Prop :=
  ∃ s : SpatialData, NumericalLocalConditions s ∧ TorusJointSupply s
/-- The returned package uses the spatial witness carrying the supplied bound. -/
def StiffnessCheckpointStatement : Prop :=
  TorusThermalSupplyStatement → ∃ s : SpatialData,
    NumericalLocalConditions s ∧ TorusJointSupply s ∧ StiffnessPackageStatement s.alpha0

end SFLean.Full.Challenge.V2.Stiffness
