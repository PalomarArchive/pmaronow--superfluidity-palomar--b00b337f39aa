module

public import SFLean.Full.Thermal.Sandwich.Definitions
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Continuum form evolution. The form-domain and operator-domain tasks are distinct. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators Topology
namespace SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def HeatActionStatement (K : Hamiltonian H I) : Prop :=
  HeatRegular K → ∀ t : ℝ, 0 ≤ t → ∀ f : H,
    HasSum (fun i => ((Real.exp (-t * K.energy i) : ℂ) *
      inner ℂ (K.basis i) f) • K.basis i) (heat K t f)

def HeatStrongContinuityStatement (K : Hamiltonian H I) : Prop :=
  HeatRegular K → ∀ f : H, ContinuousOn (fun t => heat K t f) (Ici 0)

def HeatPositiveCompactStatement (K : Hamiltonian H I) : Prop :=
  HeatRegular K → ∀ t : ℝ, 0 < t →
    (heat K t).IsPositive ∧ IsCompactOperator (heat K t) ∧ Function.Injective (heat K t)

def HeatSmoothingStatement (K : Hamiltonian H I) : Prop :=
  HeatActionStatement K → HeatRegular K → ∀ (s : ℝ), 0 < s → ∀ f : H,
    heat K s f ∈ operatorDomain K ∧ heat K s f ∈ formDomain K ∧
      HasDerivAt (fun t => heat K t f) (-generator K (heat K s f)) s

def SpectralFormPairingStatement (K : Hamiltonian H I) : Prop :=
  HeatRegular K → ∀ f ∈ formDomain K, ∀ g ∈ operatorDomain K,
    Summable (fun i => (K.energy i : ℂ) * star (inner ℂ (K.basis i) f) *
      inner ℂ (K.basis i) g) ∧ inner ℂ f (generator K g) = formPair K f g

def MultiplierCalculusStatement (A : H →L[ℂ] H) : Prop :=
  A.IsSymmetric →
    (∀ r s : ℝ, multiplier A r * multiplier A s = multiplier A (r + s)) ∧
    (∀ s : ℝ, (multiplier A s).IsSymmetric) ∧
    ∀ a c s : ℝ, ∀ f : H,
      HasDerivAt (fun t => multiplier A (a + c * t) f)
        ((c : ℂ) • A (multiplier A (a + c * s) f)) s

/-- Regularity uses only positive-time smoothing and strong continuity at zero. -/
def EvolutionRegularityStatement (S : SandwichData H I) : Prop :=
  HeatActionStatement S.base → HeatStrongContinuityStatement S.base →
    HeatPositiveCompactStatement S.base → HeatSmoothingStatement S.base →
    MultiplierCalculusStatement S.A → ValidSandwich S →
      evolution S 0 = 1 ∧ evolution S S.time = sandwich S ∧
      (∀ f : H, ContinuousOn (fun s => evolution S s f) (Icc 0 S.time)) ∧
      (∀ s ∈ Icc 0 S.time, Function.Injective (evolution S s)) ∧
      (∀ s ∈ Ioc 0 S.time, ∀ f : H, evolution S s f ∈ formDomain S.base) ∧
      (sandwich S).IsPositive ∧ IsCompactOperator (sandwich S)

def FormEvolutionDerivativeStatement (S : SandwichData H I) : Prop :=
  HeatActionStatement S.base → HeatSmoothingStatement S.base →
    SpectralFormPairingStatement S.base → MultiplierCalculusStatement S.A →
    ValidSandwich S → ∀ s ∈ Ioc 0 S.time, ∀ f₀ : H,
      ∃ d : ℝ, HasDerivAt (fun t => ‖evolution S t f₀‖ ^ 2) d s ∧
        d / 2 = (2 / S.time) * (inner ℂ (evolution S s f₀)
          (S.A (evolution S s f₀))).re -
          (formPair S.base (multiplier S.A (-1 + 2 * s / S.time) (evolution S s f₀))
            (multiplier S.A (1 - 2 * s / S.time) (evolution S s f₀))).re

def EvolutionEnergyStatement (S : SandwichData H I) : Prop :=
  ∀ s ∈ Ioc 0 S.time, ∀ f₀ : H,
    ∃ d : ℝ, HasDerivAt (fun t => ‖evolution S t f₀‖ ^ 2) d s ∧
      d / 2 ≤ -formValue S.tilted (evolution S s f₀)

def BoundedPerturbationSpectrumStatement (K : Hamiltonian H I)
    (A G : H →L[ℂ] H) (δ : ℝ) : Prop :=
  HeatRegular K → 0 < δ → A.IsSymmetric → G.IsPositive →
    ∃ L : Hamiltonian H I, HeatRegular L ∧ TiltedForm K L A G δ

theorem tiltedQuadratic (S : SandwichData H I) (hS : ValidSandwich S)
    (f : H) (hf : f ∈ formDomain S.base) :
    formValue S.tilted f = formValue S.base f -
      (2 / S.time) * (inner ℂ f (S.A f)).re - (inner ℂ f (S.G f)).re := by
  have h := congrArg Complex.re (hS.2.2.2.2.2.2.2 f hf f hf)
  simpa [formValue, fieldOperator, inner_add_right, inner_smul_right,
    Complex.mul_re, sub_sub] using h

theorem interpolationSquare (δ s : ℝ) (hδ : 0 < δ) (hs : s ∈ Ioc 0 δ) :
    (-1 + 2 * s / δ) ^ 2 ≤ 1 := by
  have hh : 0 ≤ s / δ := div_nonneg hs.1.le hδ.le
  have hh' : s / δ ≤ 1 := (div_le_one hδ).2 hs.2
  have he : 2 * s / δ = 2 * (s / δ) := by ring
  rw [he]
  nlinarith [sq_nonneg (s / δ)]

theorem evolutionEnergy (S : SandwichData H I) (hS : ValidSandwich S)
    (hregular : evolution S 0 = 1 ∧ evolution S S.time = sandwich S ∧
      (∀ f : H, ContinuousOn (fun s => evolution S s f) (Icc 0 S.time)) ∧
      (∀ s ∈ Icc 0 S.time, Function.Injective (evolution S s)) ∧
      (∀ s ∈ Ioc 0 S.time, ∀ f : H, evolution S s f ∈ formDomain S.base) ∧
      (sandwich S).IsPositive ∧ IsCompactOperator (sandwich S))
    (hderivative : ∀ s ∈ Ioc 0 S.time, ∀ f₀ : H,
      ∃ d : ℝ, HasDerivAt (fun t => ‖evolution S t f₀‖ ^ 2) d s ∧
        d / 2 = (2 / S.time) * (inner ℂ (evolution S s f₀)
          (S.A (evolution S s f₀))).re -
          (formPair S.base (multiplier S.A (-1 + 2 * s / S.time) (evolution S s f₀))
            (multiplier S.A (1 - 2 * s / S.time) (evolution S s f₀))).re) :
    EvolutionEnergyStatement S := by
  intro s hs f₀
  obtain ⟨d, hd, he⟩ := hderivative s hs f₀
  refine ⟨d, hd, ?_⟩
  let f := evolution S s f₀
  have hf : f ∈ formDomain S.base := hregular.2.2.2.2.1 s hs f₀
  have hg : 0 ≤ (inner ℂ f (S.G f)).re := hS.2.2.2.2.1.re_inner_nonneg_right f
  have hp := hS.2.2.2.2.2.1.2 (-1 + 2 * s / S.time) f hf
  have ht := tiltedQuadratic S hS f hf
  have hu := interpolationSquare S.time s hS.1 hs
  have hmul := mul_le_mul_of_nonneg_right hu hg
  have hn : -(-1 + 2 * s / S.time) = 1 - 2 * s / S.time := by ring
  rw [hn] at hp
  change d / 2 ≤ -formValue S.tilted f
  change d / 2 = (2 / S.time) * (inner ℂ f (S.A f)).re - _ at he
  linarith

end SFLean.Full.Thermal.Sandwich
