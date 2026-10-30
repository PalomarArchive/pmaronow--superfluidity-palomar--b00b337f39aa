module

public import SFLean.Full.NCRI.ScaledAssembly
public import SFLean.Full.NCRI.Limits

@[expose] public section

/-! Scalar ceiling choices are separated from physical dilation and nonemptiness. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

def physicalScale (s : Spatial) (a ρ : ℝ) : ℝ := (s.alpha0/(a*ρ)) ^ (1/2 : ℝ)
def physicalConstant0 (s : Spatial) (Dmin : ℝ) : ℝ :=
  min (s.alpha0^3/(16*Dmin^2)) (1/100)
def rescaledAlpha (Ω : Set R3) (N : ℕ) (L : Length) (a u : ℝ) : ℝ :=
  density Ω N L*a*u^2
def scaleChoice (s : Spatial) (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (δ : Duration) (Dmin : ℝ) (K₀ : ℕ) (K : LatticeScale) (u : ℝ) : Prop :=
  0 < u ∧ K₀ ≤ K.val ∧ L.val = u*K.val ∧
  density Ω N (latticeLength K) = density Ω N L*u^3 ∧
  Dmin ≤ density Ω N (latticeLength K) ∧
  density Ω N (latticeLength K) ≤ referenceDensity s a (density Ω N L) ∧
  rescaledAlpha Ω N L a u ∈ Icc (s.alpha0/2) (2*s.alpha0) ∧
  u^2*T.val ≤ s.alpha0/(16*Real.log (density Ω N (latticeLength K))) ∧
  δ.val < (u^2*T.val)⁻¹ ∧
  rescaledAlpha Ω N L a u / density Ω N (latticeLength K) = a/u

def ScalarRescalingStatement : Prop :=
  ∀ s : Spatial, 2 ≤ s.alpha0 → ∀ (δ : Duration) (Dmin : ℝ), δ.val ≤ 2 → 2 < Dmin →
    s.alpha0/(16*Real.log Dmin) ≤ 1/4 →
    ∀ Ω : Set R3, 0 < size Ω → ∀ K₀ : ℕ, 8 ≤ K₀ →
    ∀ a ρ₁ ρ₂ : ℝ, 0 < a → 0 < ρ₁ → ρ₁ ≤ ρ₂ →
    ρ₂*a^3 ≤ 2*physicalConstant0 s Dmin →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : Length, L₀ ≤ L.val → ∀ N : ℕ,
    density Ω N L ∈ Icc ρ₁ ρ₂ → ∀ T : Temperature,
    T.val ≤ temperatureStar s a (density Ω N L) →
    ∃ K : LatticeScale, ∃ u : ℝ, scaleChoice s Ω N L a T δ Dmin K₀ K u

def ConfigurationDilationStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (u : ℝ) (hu : 0 < u),
    (configuration Ω N L a).Nonempty ↔
      (configuration Ω N (scaleLength u hu L) (a/u)).Nonempty

def PhysicalPowerStatement : Prop :=
  ∀ (s : Spatial) (a ρ D c : ℝ), 0 < s.alpha0 → 0 < a → 0 < ρ → 0 < D →
    D ≤ referenceDensity s a ρ → 0 ≤ c →
    c/s.alpha0 ^ (9/8 : ℝ)*(ρ*a^3) ^ (3/8 : ℝ) ≤ c*D ^ (-(3/4) : ℝ)

def PhysicalNormalizationStatement : Prop :=
  ∀ c D u T L K ρ : ℝ, 0 < u → 0 < T → 0 < D →
    D = ρ*u^3 → L = u*K →
    u^4*(c*D ^ (1/4 : ℝ)*(u^2*T)⁻¹*K^5) =
      (c*D ^ (-(3/4) : ℝ))*(ρ*L^5)/T

end SFLean.Full.NCRI
