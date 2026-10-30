module

public import SFLean.Full.NCRI.AreaInputs

@[expose] public section

/-! Theorem 1.2 and the container clause of Remark 1.7, with all quantifiers visible. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

def UniformAreaStatement (s : Spatial) (Ω : Set R3) (c₀ c₁ : ℝ) : Prop :=
  ∀ a ρ₁ ρ₂ : ℝ, 0 < a → 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂*a^3 ≤ 2*c₀ →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : Length, L₀ ≤ L.val → ∀ N : ℕ,
    density Ω N L ∈ Icc ρ₁ ρ₂ → ∀ T : Temperature,
    T.val ≤ temperatureStar s a (density Ω N L) →
    (configuration Ω N L a).Nonempty ∧
      c₁*(density Ω N L*a^3) ^ (3/8 : ℝ) ≤ normalizedArea Ω N L a T (density Ω N L)

/-- A single L₀ precedes L,N,T,n,x₀, including the closed temperature endpoint. -/
def UniformNcriStatement (s : Spatial) (Ω : Set R3) (c₀ c₁ : ℝ) : Prop :=
  ∀ a ρ₁ ρ₂ : ℝ, 0 < a → 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂*a^3 ≤ 2*c₀ →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : Length, L₀ ≤ L.val → ∀ N : ℕ,
    density Ω N L ∈ Icc ρ₁ ρ₂ → ∀ T : Temperature,
    T.val ≤ temperatureStar s a (density Ω N L) →
    (configuration Ω N L a).Nonempty ∧
    c₁*(density Ω N L*a^3) ^ (3/8 : ℝ) ≤ normalizedArea Ω N L a T (density Ω N L) ∧
    ∀ n x₀ : R3, ‖n‖ = 1 → 0 < classicalInertia Ω N L a T n x₀ ∧
      (2*c₁/(size Ω*radius Ω x₀^2))*(density Ω N L*a^3) ^ (3/8 : ℝ) ≤
        fraction Ω N L a T n x₀

def thermodynamicSequence (Ω : Set R3) (N : ℕ → ℕ) (L : ℕ → Length) (ρ : ℝ) : Prop :=
  Tendsto N atTop atTop ∧ Tendsto (fun k => (L k).val) atTop atTop ∧
    Tendsto (fun k => density Ω (N k) (L k)) atTop (𝓝 ρ)

def MainAtStatement (s : Spatial) (Ω : Set R3) (c₀ c₁ : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ*a^3 ≤ c₀ → ∀ T : Temperature,
    T.val < temperatureStar s a ρ → ∀ (N : ℕ → ℕ) (L : ℕ → Length),
    thermodynamicSequence Ω N L ρ →
    lowerLimit (fun k => normalizedArea Ω (N k) (L k) a T ρ)
      (c₁*(ρ*a^3) ^ (3/8 : ℝ)) ∧
    ∀ n x₀ : R3, ‖n‖ = 1 → lowerLimit (fun k => fraction Ω (N k) (L k) a T n x₀)
      ((2*c₁/(size Ω*radius Ω x₀^2))*(ρ*a^3) ^ (3/8 : ℝ))

def ThmMainNcriStatement (s : Spatial) : Prop :=
  ∀ Ω : Set R3, geometric Ω → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
    UniformNcriStatement s Ω c₀ c₁ ∧ MainAtStatement s Ω c₀ c₁

/-- The unrotated coordinate estimate and a common shape threshold suffice for all n. -/
def CoordinateWindowStatement (s : Spatial) (Ω : Set R3) (c₀ c₁ : ℝ) : Prop :=
  ∀ a ρ₁ ρ₂ : ℝ, 0 < a → 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂*a^3 ≤ 2*c₀ →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : Length, L₀ ≤ L.val → ∀ N : ℕ,
    density Ω N L ∈ Icc ρ₁ ρ₂ → ∀ T : Temperature,
    T.val ≤ temperatureStar s a (density Ω N L) →
    (configuration Ω N L a).Nonempty ∧
    ∀ Q : Rotation, properRotation Q →
      c₁*(density Ω N L*a^3) ^ (3/8 : ℝ) * (density Ω N L*L.val^5)/T.val ≤
        directionalVariance (rotate Q Ω) N L a T e3

end SFLean.Full.NCRI
