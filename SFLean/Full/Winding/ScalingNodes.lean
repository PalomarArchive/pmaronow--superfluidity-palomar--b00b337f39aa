module

public import SFLean.Full.Winding.MomentNodes

@[expose] public section

/-! Closed leaves for Corollary 3.12 and the upper parts of Corollary 1.4.
Weak convergence is stated through every bounded continuous real test function.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.Winding
open SFLean.Full.Defs.Paths

def SubgaussianLaw (ν : Measure R3) (q : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ t : R3, laplace ν id t ≤ ENNReal.ofReal (Real.exp (q * ‖t‖ ^ 2))
def GenericRadialMomentStatement : Prop :=
  ∀ (ν : Measure R3) (q : ℝ), 0 < q → SubgaussianLaw ν q →
    ∀ p : ℝ, 1 ≤ p → radialMoment ν id p ≤
      ENNReal.ofReal ((3 : ℝ)^p * p * (4*q)^(p/2) * Real.Gamma (p/2))
def TightnessFromMomentsStatement : Prop :=
  ∀ (ν : ℕ → Measure R3), (∀ k, IsProbabilityMeasure (ν k)) →
    ∀ C : ℝ, 0 ≤ C → (∀ k, radialMoment (ν k) id 2 ≤ ENNReal.ofReal C) →
      IsTightMeasureSet (Set.range ν)
def WeakLaplaceStatement : Prop :=
  ∀ (ν : ℕ → Measure R3) (νInf : Measure R3) (q : ℝ), 0 < q →
    (∀ k, SubgaussianLaw (ν k) q) → IsProbabilityMeasure νInf → weaklyConverges ν νInf →
      ∀ t : R3, laplace νInf id t ≤ ENNReal.ofReal (Real.exp (q * ‖t‖ ^ 2))
def WeakSymmetryStatement : Prop :=
  ∀ (ν : ℕ → Measure R3) (νInf : Measure R3),
    (∀ k, IsProbabilityMeasure (ν k)) → IsProbabilityMeasure νInf →
    (∀ k, (ν k).map (fun x => -x) = ν k) → weaklyConverges ν νInf →
      νInf.map (fun x => -x) = νInf
def WeakMomentTransportStatement : Prop :=
  ∀ (ν : ℕ → Measure R3) (νInf : Measure R3),
    (∀ k, IsProbabilityMeasure (ν k)) → IsProbabilityMeasure νInf → weaklyConverges ν νInf →
    ∀ C : ℝ, 0 ≤ C → (∀ k, radialMoment (ν k) id 4 ≤ ENNReal.ofReal C) →
      MemLp (id : R3 → R3) 2 νInf ∧
      (∀ i, Integrable (fun x : R3 => x i) νInf ∧
        Tendsto (fun k => ∫ x, x i ∂ν k) atTop (𝓝 (∫ x, x i ∂νInf))) ∧
      (∀ i j, Integrable (fun x : R3 => x i*x j) νInf ∧
        Tendsto (fun k => ∫ x, x i*x j ∂ν k) atTop (𝓝 (∫ x, x i*x j ∂νInf)))
def ScaledLawTransportStatement : Prop :=
  ThmIdSubgaussianStatement → ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (r : ℝ),
    Std N L a → IsProbabilityMeasure (scaledLaw N L a β r) ∧
      (scaledLaw N L a β r).map (fun x => -x) = scaledLaw N L a β r ∧
      MemLp (id : R3 → R3) 2 (scaledLaw N L a β r) ∧
      (∫ x, x ∂scaledLaw N L a β r) = 0 ∧
      isotropic (covariance (scaledLaw N L a β r) id)
        (r^2 * variance (bose N L a β) (fun s => winding N L s 0))
def FiniteScalingStatement : Prop :=
  ThmIdSubgaussianStatement → CorIdTailsStatement →
  ∀ (N : ℕ → ℕ) (L : ℕ → Length) (a : ℝ) (β : ℕ → Duration) (lam : ℝ),
    (∀ k, Std (N k) (L k) a) → 0 < lam →
    (∀ k, (β k).val * N k / (L k).val ^ 3 ≤ lam) → ScaledFiniteConclusion N L a β lam
def ScaledLaplaceLawStatement : Prop :=
  ThmIdSubgaussianStatement →
  ∀ (N : ℕ → ℕ) (L : ℕ → Length) (a : ℝ) (β : ℕ → Duration) (lam : ℝ),
    (∀ k, Std (N k) (L k) a) → 0 < lam →
    (∀ k, (β k).val * N k / (L k).val ^ 3 ≤ lam) →
      ∀ k, SubgaussianLaw (scaledLaw (N k) (L k) a (β k) (Real.sqrt (L k).val)⁻¹) lam
def CompactScalingStatement : Prop :=
  ThmIdSubgaussianStatement → ScaledLawTransportStatement → ScaledLaplaceLawStatement →
  GenericRadialMomentStatement → TightnessFromMomentsStatement → WeakLaplaceStatement → WeakSymmetryStatement →
  ∀ (N : ℕ → ℕ) (L : ℕ → Length) (a : ℝ) (β : ℕ → Duration) (lam : ℝ),
    (∀ k, Std (N k) (L k) a) → 0 < lam →
    (∀ k, (β k).val * N k / (L k).val ^ 3 ≤ lam) → ScaledCompactConclusion N L a β lam
def ScaledLowerTailStatement : Prop :=
  CorIdTailsStatement →
  ∀ (N : ℕ → ℕ) (L : ℕ → Length) (a : ℝ) (β : ℕ → Duration) (lam c : ℝ),
    (∀ k, Std (N k) (L k) a) → 0 < lam → 0 < c →
    (∀ k, (β k).val * N k / (L k).val ^ 3 ≤ lam) →
    (∀ k, c * (L k).val ≤ variance (bose (N k) (L k) a (β k))
      (fun s => winding (N k) (L k) s 0)) →
    ∀ k, ∀ u : R3, ‖u‖ = 1 → ENNReal.ofReal (c ^ 2 / (256 * lam ^ 2)) ≤
      (bose (N k) (L k) a (β k))
        {s | Real.sqrt (c * (L k).val / 2) ≤ |directional (N k) (L k) u s|}
def ScaledLimitCovarianceStatement : Prop :=
  ThmIdSubgaussianStatement → ScaledLawTransportStatement → ScaledLaplaceLawStatement →
  GenericRadialMomentStatement → WeakMomentTransportStatement →
  ∀ (N : ℕ → ℕ) (L : ℕ → Length) (a : ℝ) (β : ℕ → Duration) (lam c : ℝ),
    (∀ k, Std (N k) (L k) a) → 0 < lam → 0 < c →
    (∀ k, (β k).val * N k / (L k).val ^ 3 ≤ lam) →
    (∀ k, c * (L k).val ≤ variance (bose (N k) (L k) a (β k))
      (fun s => winding (N k) (L k) s 0)) →
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ νInf : Measure R3, IsProbabilityMeasure νInf →
      weaklyConverges (fun k => scaledLaw (N (φ k)) (L (φ k)) a (β (φ k))
        (Real.sqrt (L (φ k)).val)⁻¹) νInf →
      MemLp (id : R3 → R3) 2 νInf ∧ ∃ vInf : ℝ, c ≤ vInf ∧ vInf ≤ 2 * lam ∧
        isotropic (covariance νInf id) vInf
def MainScaledMGFStatement : Prop :=
  ThmMainWindingStatement →
  ∀ (N : ℕ) (L : Length) (a ρ : ℝ) (β : Duration), Std N L a → 0 < ρ →
    ∀ t : R3, laplace (bose N L a β)
      (scaledWinding N L (Real.sqrt (β.val * ρ * L.val))⁻¹) t ≤
        ENNReal.ofReal (Real.exp (N * ‖t‖ ^ 2 / (ρ * L.val ^ 3)))
def DensityMajorantStatement : Prop :=
  ∀ (N : ℕ → ℕ) (L : ℕ → Length) (ρ : ℝ), 0 < ρ →
    Tendsto (fun k => density (N k) (L k)) atTop (𝓝 ρ) →
      ∃ d : ℝ, 0 < d ∧ ∀ k, density (N k) (L k) ≤ d*ρ
def MainScaledMomentStatement : Prop :=
  ThmIdSubgaussianStatement → GenericRadialMomentStatement →
  ∀ (N : ℕ) (L : Length) (a ρ d p : ℝ) (β : Duration), Std N L a → 0 < ρ → 0 < d →
    density N L ≤ d*ρ → 1 ≤ p →
    radialMoment (bose N L a β) (scaledWinding N L (Real.sqrt (β.val * ρ * L.val))⁻¹) p ≤
      ENNReal.ofReal ((3 : ℝ)^p * p * (4*d)^(p/2) * Real.Gamma (p/2))

end SFLean.Full.Winding
