module

public import SFLean.Full.Thermal.Sandwich.Colors
public import SFLean.Full.Thermal.Sandwich.Evolution

@[expose] public section

/-! Local form and invariant-subspace interfaces requested from the operator package. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators
namespace SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}
variable (B : ColorGeometry X N C)
variable {I : Type*} {J : Assignment N C → Type*}

def SectorFormRealization (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ)) : Prop :=
  (∀ f, f ∈ formDomain L ↔ ∀ σ, f σ ∈ formDomain (K σ)) ∧
    ∀ f ∈ formDomain L, ∀ g ∈ formDomain L,
      formPair L f g = ∑ σ, formPair (K σ) (f σ) (g σ)

def absoluteFormEnergy {E A : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (K : Hamiltonian E A) (f : E) : ℝ :=
  ∑' i, |K.energy i| * ‖inner ℂ (K.basis i) f‖ ^ 2

def FiniteCoreColorBoundStatement
    (K₀ : Hamiltonian (OriginalLabelled B) I)
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ))
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ σ, ∀ f : OriginalLabelled B,
    f ∈ Submodule.span ℂ (Set.range K₀.basis) →
      V f σ ∈ formDomain (K σ) ∧ absoluteFormEnergy (K σ) (V f σ) ≤
        C₀ * (‖f‖ ^ 2 + absoluteFormEnergy K₀ f)

/-- The uniform estimate on the finite spectral core extends to the complete form domain. -/
def LocalColorDomainStatement
    (K₀ : Hamiltonian (OriginalLabelled B) I)
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ))
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B) : Prop :=
  FiniteCoreColorBoundStatement B K₀ K V →
    ∀ f ∈ formDomain K₀, ∀ σ, V f σ ∈ formDomain (K σ)

def FiniteColorDomainStatement
    (K₀ : Hamiltonian (OriginalLabelled B) I)
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B) : Prop :=
  ∀ f ∈ formDomain K₀, V f ∈ formDomain L

def SectorMultiplierRealization
    (A : ColoredLabelled B →L[ℂ] ColoredLabelled B)
    (a : ∀ σ, MeasureTheory.Lp ℂ 2 (B.law.restrict (colorAllowed B σ)) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (B.law.restrict (colorAllowed B σ))) : Prop :=
  ∀ (t : ℝ) f σ, multiplier A t f σ = multiplier (a σ) t (f σ)

def FiniteColorHeatRegularStatement
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ)) : Prop :=
  SectorFormRealization B L K → (∀ σ, HeatRegular (K σ)) → HeatRegular L

def FiniteColorOperatorRealizationStatement
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ)) : Prop :=
  (∀ σ, HeatRegular (K σ)) →
    ∃ L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ),
      SectorFormRealization B L K ∧ HeatRegular L

def DirectSumHeatStatement
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ)) : Prop :=
  SectorFormRealization B L K → HeatRegular L → (∀ σ, HeatRegular (K σ)) →
    ∀ t : ℝ, 0 ≤ t → ∀ f σ, heat L t f σ = heat (K σ) t (f σ)

def FiniteColorProductRuleStatement
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ))
    (A G : ColoredLabelled B →L[ℂ] ColoredLabelled B)
    (a g : ∀ σ, MeasureTheory.Lp ℂ 2 (B.law.restrict (colorAllowed B σ)) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (B.law.restrict (colorAllowed B σ))) : Prop :=
  SectorFormRealization B L K → SectorMultiplierRealization B A a →
    (∀ f σ, G f σ = g σ (f σ)) →
    (∀ σ, MultiplierProductRule (K σ) (a σ) (g σ)) → MultiplierProductRule L A G

section Restriction
variable {H F E D : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]

def FormRestriction {AIndex BIndex : Type*}
    (K : Hamiltonian H AIndex) (L : Hamiltonian F BIndex) (i : H →ₗᵢ[ℂ] F) : Prop :=
  (∀ f, f ∈ formDomain K ↔ i f ∈ formDomain L) ∧
    ∀ f ∈ formDomain K, ∀ g ∈ formDomain K, formPair K f g = formPair L (i f) (i g)

def SubspaceHeatRegularityStatement {AIndex BIndex : Type*}
    (K : Hamiltonian H AIndex) (L : Hamiltonian F BIndex) (i : H →ₗᵢ[ℂ] F) : Prop :=
  HeatRegular L → FormRestriction K L i → HeatRegular K

def FormProjectionCommutation (K : Hamiltonian H I) (P : H →L[ℂ] H) : Prop :=
  P.IsSymmetric ∧ P * P = P ∧
    (∀ f ∈ formDomain K, P f ∈ formDomain K) ∧
    ∀ f ∈ formDomain K, ∀ g ∈ formDomain K, formPair K (P f) g = formPair K f (P g)

def HeatProjectionCommutationStatement (K : Hamiltonian H I) : Prop :=
  HeatRegular K → ∀ P : H →L[ℂ] H, FormProjectionCommutation K P →
    ∀ t : ℝ, 0 ≤ t → heat K t * P = P * heat K t

def InvariantHeatRestrictionStatement {AIndex BIndex : Type*}
    (K : Hamiltonian H AIndex) (L : Hamiltonian F BIndex) (i : H →ₗᵢ[ℂ] F) : Prop :=
  HeatRegular K → HeatRegular L → FormRestriction K L i →
    FormProjectionCommutation L (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) →
      ∀ t : ℝ, 0 ≤ t → (heat L t).comp i.toContinuousLinearMap =
        i.toContinuousLinearMap.comp (heat K t)

def RestrictedMultiplierProductRuleStatement {AIndex BIndex : Type*}
    (K : Hamiltonian H AIndex) (L : Hamiltonian F BIndex) (i : H →ₗᵢ[ℂ] F)
    (a g : H →L[ℂ] H) (A G : F →L[ℂ] F) : Prop :=
  FormRestriction K L i → MultiplierProductRule L A G →
    (∀ t : ℝ, (multiplier A t).comp i.toContinuousLinearMap =
      i.toContinuousLinearMap.comp (multiplier a t)) →
    G.comp i.toContinuousLinearMap = i.toContinuousLinearMap.comp g →
      MultiplierProductRule K a g

def SymmetricColorRestrictionStatement (i : H →ₗᵢ[ℂ] E) (j : F →ₗᵢ[ℂ] D)
    (V : E →L[ℂ] D) (U : E →ₗᵢ[ℂ] D) (A : D →L[ℂ] D) : Prop :=
  A.IsSymmetric → V = (multiplier A 1).comp U.toContinuousLinearMap →
    (∀ f : H, U (i f) ∈ Set.range j) →
    (∀ f : F, A (j f) ∈ Set.range j) →
    ∃ (v : H →L[ℂ] F) (u : H →ₗᵢ[ℂ] F) (a : F →L[ℂ] F),
      a.IsSymmetric ∧ j.toContinuousLinearMap.comp v = V.comp i.toContinuousLinearMap ∧
      j.toContinuousLinearMap.comp u.toContinuousLinearMap =
        U.toContinuousLinearMap.comp i.toContinuousLinearMap ∧
      j.toContinuousLinearMap.comp a = A.comp j.toContinuousLinearMap ∧
      v = (multiplier a 1).comp u.toContinuousLinearMap

end Restriction

theorem finiteColorDomain
    (K₀ : Hamiltonian (OriginalLabelled B) I)
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ))
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B)
    (hsector : SectorFormRealization B L K)
    (hbound : FiniteCoreColorBoundStatement B K₀ K V)
    (hlocal : LocalColorDomainStatement B K₀ K V) :
    FiniteColorDomainStatement B K₀ L V := by
  intro f hf
  exact (hsector.1 (V f)).mpr (hlocal hbound f hf)

end SFLean.Full.Thermal.Sandwich
