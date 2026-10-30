module

public import SFLean.Full.Thermal.Sandwich.OperatorAdapters

@[expose] public section

/-! Sector kinetic forms specify the color gaps and the absence of marked interactions. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators
namespace SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C d : ℕ}
variable (B : ColorGeometry X N C)

abbrev SectorSpace (σ : Assignment N C) := Lp ℂ 2 (B.law.restrict (colorAllowed B σ))
abbrev SectorJet (σ : Assignment N C) := PiLp 2
  (fun _ : Option (Fin N × Fin d) => SectorSpace B σ)

def kineticCoefficient (c₁ : ℝ) (σ : Assignment N C) (i : Fin N) : ℝ :=
  match σ i with | none => 1 | some _ => c₁

def sectorGap (σ : Assignment N C) : ℝ :=
  ∑ i, match σ i with | none => 0 | some n => B.gap n

def sectorKineticPair (c₁ : ℝ) (σ : Assignment N C)
    (grad : SectorSpace B σ → (Fin N × Fin d) → SectorSpace B σ)
    (f g : SectorSpace B σ) : ℂ :=
  (∑ i, (kineticCoefficient c₁ σ i : ℂ) *
    ∑ j, inner ℂ (grad f (i,j)) (grad g (i,j))) + (sectorGap B σ : ℂ) * inner ℂ f g

def assembledJet (σ : Assignment N C) (f : SectorSpace B σ)
    (g : (Fin N × Fin d) → SectorSpace B σ) : SectorJet (d := d) B σ :=
  WithLp.toLp 2 (fun p => match p with | none => f | some i => g i)

/-- The supplied core is the geometry package's smooth Dirichlet core, with its gradients. -/
def SectorHamiltonianIdentificationStatement {J : Assignment N C → Type*}
    (c₁ : ℝ) (core : ∀ σ, Set (SectorJet (d := d) B σ))
    (K : ∀ σ, Hamiltonian (SectorSpace B σ) (J σ))
    (grad : ∀ σ, SectorSpace B σ → (Fin N × Fin d) → SectorSpace B σ) : Prop :=
  ∀ σ,
    (∀ f, f ∈ formDomain (K σ) ↔
      ∃ z ∈ closure (core σ), z none = f) ∧
    (∀ f ∈ formDomain (K σ), assembledJet B σ f (grad σ f) ∈ closure (core σ)) ∧
    ∀ f ∈ formDomain (K σ), ∀ g ∈ formDomain (K σ),
      formPair (K σ) f g = sectorKineticPair B c₁ σ (grad σ) f g

def gradientField (c₁ : ℝ) (da : X → Fin d → ℝ) (x : Configuration X N) : ℝ :=
  c₁ * ∑ i, ∑ j, da (x i) j ^ 2

def SectorExponentialFormula
    (A : ∀ σ, SectorSpace B σ →L[ℂ] SectorSpace B σ) : Prop :=
  ∀ σ (t : ℝ) f, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
    multiplier (A σ) t f x = (Real.exp (t * totalColorLog B x) : ℂ) * f x

def SectorGradientFieldFormula (c₁ : ℝ) (da : X → Fin d → ℝ)
    (G : ∀ σ, SectorSpace B σ →L[ℂ] SectorSpace B σ) : Prop :=
  ∀ σ f, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
    G σ f x = (gradientField c₁ da x : ℂ) * f x

def SectorMultiplierChainRuleStatement {J : Assignment N C → Type*}
    (K : ∀ σ, Hamiltonian (SectorSpace B σ) (J σ))
    (A : ∀ σ, SectorSpace B σ →L[ℂ] SectorSpace B σ)
    (grad : ∀ σ, SectorSpace B σ → (Fin N × Fin d) → SectorSpace B σ)
    (da : X → Fin d → ℝ) : Prop :=
  ∀ σ (t : ℝ) f, f ∈ formDomain (K σ) →
    multiplier (A σ) t f ∈ formDomain (K σ) ∧
    ∀ i j, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      grad σ (multiplier (A σ) t f) (i,j) x =
        (Real.exp (t * totalColorLog B x) : ℂ) *
          (grad σ f (i,j) x + (t * da (x i) j : ℝ) * f x)

def SectorProductRuleFromGradientsStatement {J : Assignment N C → Type*}
    (c₁ : ℝ) (core : ∀ σ, Set (SectorJet (d := d) B σ))
    (K : ∀ σ, Hamiltonian (SectorSpace B σ) (J σ))
    (A G : ∀ σ, SectorSpace B σ →L[ℂ] SectorSpace B σ)
    (grad : ∀ σ, SectorSpace B σ → (Fin N × Fin d) → SectorSpace B σ)
    (da : X → Fin d → ℝ) : Prop :=
  1 ≤ c₁ → SectorHamiltonianIdentificationStatement B c₁ core K grad →
    SectorExponentialFormula B A → SectorGradientFieldFormula B c₁ da G →
    SectorMultiplierChainRuleStatement B K A grad da →
    ∀ σ, MultiplierProductRule (K σ) (A σ) (G σ)

end SFLean.Full.Thermal.Sandwich
