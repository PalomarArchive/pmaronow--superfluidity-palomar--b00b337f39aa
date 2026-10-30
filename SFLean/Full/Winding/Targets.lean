module

public import SFLean.Full.Winding.Vocabulary

@[expose] public section

/-! Targets of ARCH-PATH. All laws and observables are the concrete path objects. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.Winding
open SFLean.Full.Defs.Paths

/-- Theorem 3.10 (`thm:id-subgaussian`), overlap assertions, P:1338–1346. -/
def OverlapConclusion (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : Prop :=
  (∀ v, 0 ≤ overlap N L a β v ∧ overlap N L a β v ≤ partition N L a β) ∧
  overlap N L a β 0 = partition N L a β ∧
  ∀ v, latticeShift L v → overlap N L a β v = partition N L a β
/-- Exact MGF identity, upper bound, and the equality lattice as printed. -/
def LaplaceConclusion (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : Prop :=
  ∀ t : R3,
    laplace (bose N L a β) (winding N L) t < ⊤ ∧
    laplace (bose N L a β) (winding N L) t =
      gaussianBound N L β t * overlap N L a β (shearVector L β t) / partition N L a β ∧
    laplace (bose N L a β) (winding N L) t ≤ gaussianBound N L β t ∧
    (equalityLattice L β t → laplace (bose N L a β) (winding N L) t = gaussianBound N L β t)
def SymmetryConclusion (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : Prop :=
  (∀ S : SignedPermutation,
    (windingLaw N L a β).map (signedAction S) = windingLaw N L a β) ∧
  (∫ s, winding N L s ∂bose N L a β) = 0 ∧
  isotropic (covariance (bose N L a β) (winding N L))
    (variance (bose N L a β) (fun s => winding N L s 0))
def VarianceConclusion (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : Prop :=
  ∀ u : R3, MemLp (directional N L u) 2 (bose N L a β) ∧
    variance (bose N L a β) (directional N L u) ≤ sigmaSq N L β * ‖u‖ ^ 2
/-- Theorem 1.3 = Theorem 3.10 in full, P:578 and P:1335–1351. -/
def ThmIdSubgaussianStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), Std N L a →
    Regularity N L a β ∧ OverlapConclusion N L a β ∧ LaplaceConclusion N L a β ∧
    SymmetryConclusion N L a β ∧ VarianceConclusion N L a β
def ThmMainWindingStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), Std N L a →
    ∀ t : R3, laplace (bose N L a β) (winding N L) t ≤ gaussianBound N L β t

/-- Corollary 3.11 (`cor:id-tails`), including fourth moment and lower tail. -/
def CorIdTailsStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), Std N L a →
    ∀ u : R3, ‖u‖ = 1 →
      (∀ r : ℝ, 0 ≤ r → (bose N L a β) {s | r ≤ |directional N L u s|} ≤
        ENNReal.ofReal (2 * Real.exp (-r ^ 2 / (2 * sigmaSq N L β)))) ∧
      (∀ p : ℝ, 0 < p → absMoment (bose N L a β) (directional N L u) p ≤
        ENNReal.ofReal (p * (2 * sigmaSq N L β) ^ (p / 2) * Real.Gamma (p / 2))) ∧
      (∫⁻ s, ENNReal.ofReal (directional N L u s ^ 4) ∂bose N L a β) ≤
        ENNReal.ofReal (16 * sigmaSq N L β ^ 2) ∧
      (∀ v : ℝ, 0 < v → v ≤ variance (bose N L a β) (fun s => winding N L s 0) →
        ENNReal.ofReal (v ^ 2 / (64 * sigmaSq N L β ^ 2)) ≤
          (bose N L a β) {s | Real.sqrt (v / 2) ≤ |directional N L u s|})

def ScaledFiniteConclusion (N : ℕ → ℕ) (L : ℕ → Length) (a : ℝ) (β : ℕ → Duration)
    (lam : ℝ) : Prop :=
  ∀ k : ℕ,
    (∀ t : R3, laplace (bose (N k) (L k) a (β k))
      (scaledWinding (N k) (L k) (Real.sqrt (L k).val)⁻¹) t ≤
        ENNReal.ofReal (Real.exp (lam * ‖t‖ ^ 2))) ∧
    ∀ u : R3, ‖u‖ = 1 → ∀ r : ℝ, 0 ≤ r →
      (bose (N k) (L k) a (β k))
        {s | r ≤ |inner ℝ u (scaledWinding (N k) (L k) (Real.sqrt (L k).val)⁻¹ s)|} ≤
          ENNReal.ofReal (2 * Real.exp (-r ^ 2 / (4 * lam)))
def ScaledCompactConclusion (N : ℕ → ℕ) (L : ℕ → Length) (a : ℝ) (β : ℕ → Duration)
    (lam : ℝ) : Prop :=
  IsTightMeasureSet (Set.range (fun k => scaledLaw (N k) (L k) a (β k) (Real.sqrt (L k).val)⁻¹)) ∧
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ νInf : Measure R3, IsProbabilityMeasure νInf →
    weaklyConverges (fun k => scaledLaw (N (φ k)) (L (φ k)) a (β (φ k))
      (Real.sqrt (L (φ k)).val)⁻¹) νInf →
    νInf.map (fun x => -x) = νInf ∧
    ∀ t : R3, laplace νInf id t ≤ ENNReal.ofReal (Real.exp (lam * ‖t‖ ^ 2))
def ScaledNondegenerateConclusion (N : ℕ → ℕ) (L : ℕ → Length) (a : ℝ)
    (β : ℕ → Duration) (lam c : ℝ) : Prop :=
  (∀ k, ∀ u : R3, ‖u‖ = 1 → ENNReal.ofReal (c ^ 2 / (256 * lam ^ 2)) ≤
    (bose (N k) (L k) a (β k))
      {s | Real.sqrt (c * (L k).val / 2) ≤ |directional (N k) (L k) u s|}) ∧
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ νInf : Measure R3, IsProbabilityMeasure νInf →
    weaklyConverges (fun k => scaledLaw (N (φ k)) (L (φ k)) a (β (φ k))
      (Real.sqrt (L (φ k)).val)⁻¹) νInf →
    MemLp (id : R3 → R3) 2 νInf ∧ ∃ vInf : ℝ, c ≤ vInf ∧ vInf ≤ 2 * lam ∧
      isotropic (covariance νInf id) vInf
/-- Corollary 3.12 (`cor:id-scaling`), including both weak-limit assertions. -/
def CorIdScalingStatement : Prop :=
  ∀ (N : ℕ → ℕ) (L : ℕ → Length) (a : ℝ) (β : ℕ → Duration) (lam : ℝ),
    (∀ k, Std (N k) (L k) a) → 0 < lam →
    (∀ k, (β k).val * N k / (L k).val ^ 3 ≤ lam) →
    ScaledFiniteConclusion N L a β lam ∧ ScaledCompactConclusion N L a β lam ∧
    ∀ c : ℝ, 0 < c →
      (∀ k, c * (L k).val ≤ variance (bose (N k) (L k) a (β k))
        (fun s => winding (N k) (L k) s 0)) → ScaledNondegenerateConclusion N L a β lam c

/-- An auxiliary upper result for every positive density and temperature.
F004 is retained: N and L both tend to infinity. -/
def UniversalScalingUpperStatement : Prop :=
  ∀ (a ρ : ℝ) (β : Duration), 0 < ρ → ∀ (N : ℕ → ℕ) (L : ℕ → Length),
    (∀ k, Std (N k) (L k) a) → thermodynamic N L ρ →
    (∀ k, ∀ t : R3, laplace (bose (N k) (L k) a β)
      (scaledWinding (N k) (L k) (Real.sqrt (β.val * ρ * (L k).val))⁻¹) t ≤
      ENNReal.ofReal (Real.exp (N k * ‖t‖ ^ 2 / (ρ * (L k).val ^ 3)))) ∧
    ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
      radialMoment (bose (N k) (L k) a β)
        (scaledWinding (N k) (L k) (Real.sqrt (β.val * ρ * (L k).val))⁻¹) p ≤
          ENNReal.ofReal C

/-- The low-temperature regime in Theorem 1.1. Constants are explicit parameters
until the architecture for the lower theorem fixes their numerical choices. -/
def MainStiffnessRegime (c₀ α₀ κT a ρ : ℝ) (β : Duration) : Prop :=
  0 < c₀ ∧ 2 ≤ α₀ ∧ 0 < κT ∧ 0 < a ∧ 0 < ρ ∧ ρ*a^3 ≤ c₀ ∧
    ρ*a^3 < α₀^3 ∧
    β.val⁻¹ < κT*ρ*a / Real.log (α₀^(3/2 : ℝ) * (ρ*a^3)^(-1/2 : ℝ))
/-- Corollary 1.4 (`cor:main-winding-scaling`), exactly its MGF and uniform-moment
parts in the printed low-temperature regime, with F004's N,L → ∞ correction. -/
def CorMainWindingScalingUpperStatement : Prop :=
  ∀ (c₀ α₀ κT a ρ : ℝ) (β : Duration), MainStiffnessRegime c₀ α₀ κT a ρ β →
    ∀ (N : ℕ → ℕ) (L : ℕ → Length), (∀ k, Std (N k) (L k) a) → thermodynamic N L ρ →
    (∀ k, ∀ t : R3, laplace (bose (N k) (L k) a β)
      (scaledWinding (N k) (L k) (Real.sqrt (β.val * ρ * (L k).val))⁻¹) t ≤
      ENNReal.ofReal (Real.exp (N k * ‖t‖ ^ 2 / (ρ * (L k).val ^ 3)))) ∧
    ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
      radialMoment (bose (N k) (L k) a β)
        (scaledWinding (N k) (L k) (Real.sqrt (β.val * ρ * (L k).val))⁻¹) p ≤ ENNReal.ofReal C

end SFLean.Full.Winding
