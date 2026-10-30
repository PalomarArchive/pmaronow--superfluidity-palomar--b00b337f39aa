module

public import SFLean.Full.Response.TranslationNodes
public import SFLean.Full.Operators.Heat
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! Momentum construction through strong derivatives and finite matrix groups. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Response
open SFLean.Full.Operators SFLean.Full.Defs

def EnergyMultiplicityStatement : Prop :=
  TorusMinmaxSpectrumStatement → TorusHeatTraceStatement →
  ∀ N, 0 < N → ∀ L a, 0 < a → (torusAllowed N L a).Nonempty → ∀ e : ℝ,
    {i : ℕ | (minmax scalar (torusFormDomain N L a) kinetic i).toReal = e}.Finite

def GroupedSpectralEnumerationStatement : Prop :=
  TorusMinmaxSpectrumStatement → EnergyMultiplicityStatement → TorusHeatTraceStatement →
  ∀ N, 0 < N → ∀ L a, 0 < a → (torusAllowed N L a).Nonempty →
    ∃ B : EnergyBlocks N L a, SpectralBlocks B

def coordinateVector (b : Fin 3) (s : ℝ) : R3 :=
  WithLp.toLp 2 (fun c => if c = b then s else 0)

def SobolevTranslationDerivativeStatement : Prop :=
  ∀ N L a (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L), IsTranslation U →
    ∀ u ∈ torusFormDomain N L a, ∀ b : Fin 3,
      HasDerivAt (fun s => U (coordinateVector b s) (scalar u))
        (-∑ j : Fin N, gradient u (j, b)) 0

def SmoothTranslationDerivativeStatement : Prop :=
  ∀ N L a (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L), IsTranslation U →
    ∀ u ∈ torusSmoothJets N L a, ∀ b : Fin 3,
      HasDerivAt (fun s => U (coordinateVector b s) (scalar u))
        (-∑ j : Fin N, gradient u (j, b)) 0

def SmoothTranslationQuotientStatement : Prop :=
  SmoothTranslationDerivativeStatement →
  ∀ N L a (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L), IsTranslation U →
    ∀ u ∈ torusSmoothJets N L a, ∀ b : Fin 3, ∀ s : ℝ, s ≠ 0 →
      ‖s⁻¹ • (U (coordinateVector b s) (scalar u) - scalar u)‖ ≤
        ∑ j : Fin N, ‖gradient u (j, b)‖

def ClosureTranslationDerivativeStatement : Prop :=
  SmoothTranslationDerivativeStatement → SmoothTranslationQuotientStatement →
    SobolevTranslationDerivativeStatement

theorem sobolevTranslationDerivative (hsmooth : SmoothTranslationDerivativeStatement)
    (hbound : SmoothTranslationQuotientStatement) (hclosure : ClosureTranslationDerivativeStatement) :
    SobolevTranslationDerivativeStatement := hclosure hsmooth hbound

def physicalMomentum {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (k : ℕ) (b : Fin 3) : Matrix (Fin (B.size k)) (Fin (B.size k)) ℂ :=
  fun i j => inner ℂ (scalar (B.vector k i))
    (-Complex.I • ∑ m : Fin N, gradient (B.vector k j) (m, b))

def withPhysicalMomenta {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a) :
    EnergyBlocks N L a := { B with momentum := physicalMomentum B }

def translationMatrix {N : ℕ} {L : Length} {a : ℝ}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (B : EnergyBlocks N L a)
    (k : ℕ) (z : R3) : Matrix (Fin (B.size k)) (Fin (B.size k)) ℂ :=
  fun i j => inner ℂ (scalar (B.vector k i)) (U z (scalar (B.vector k j)))

def IsMatrixRepresentation (d : ℕ) (ρ : R3 → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ 0 = 1 ∧ (∀ z w, ρ (z + w) = ρ z * ρ w) ∧
  (∀ z, (ρ z).conjTranspose * ρ z = 1) ∧ ∀ i j, Continuous (fun z => ρ z i j)

def MatrixGenerator (d : ℕ) (ρ : R3 → Matrix (Fin d) (Fin d) ℂ)
    (P : Fin 3 → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ b i j, HasDerivAt (fun s => ρ (coordinateVector b s) i j) (-Complex.I * P b i j) 0

def RestrictedTranslationMatrixStatement : Prop :=
  ∀ N L a U (B : EnergyBlocks N L a), IsTranslation U → TranslationCommutes a U →
    SpectralBlocks B → ∀ k, IsMatrixRepresentation (B.size k) (translationMatrix U B k)

def RestrictedGeneratorDerivativeStatement : Prop :=
  SobolevTranslationDerivativeStatement → ∀ N L a U (B : EnergyBlocks N L a),
    IsTranslation U → SpectralBlocks B → ∀ k,
      MatrixGenerator (B.size k) (translationMatrix U B k) (physicalMomentum B k)

def FiniteGeneratorHermitianStatement : Prop :=
  ∀ d ρ P, IsMatrixRepresentation d ρ → MatrixGenerator d ρ P →
    ∀ b, (P b).IsHermitian

def FiniteGeneratorCommuteStatement : Prop :=
  ∀ d ρ P, IsMatrixRepresentation d ρ → MatrixGenerator d ρ P →
    ∀ b c, Commute (P b) (P c)

def FiniteGeneratorExponentialStatement : Prop :=
  ∀ d ρ P, IsMatrixRepresentation d ρ → MatrixGenerator d ρ P →
    (∀ b c, Commute (P b) (P c)) → ∀ z,
      ρ z = NormedSpace.exp (-Complex.I • ∑ b : Fin 3, (z b : ℂ) • P b)

def GeneratorBlockReconstructionStatement : Prop :=
  ∀ N L a U (B : EnergyBlocks N L a), IsTranslation U → TranslationCommutes a U →
    SpectralBlocks B →
    (∀ k z, translationMatrix U B k z =
      NormedSpace.exp (-Complex.I • ∑ b : Fin 3, (z b : ℂ) • physicalMomentum B k b)) →
    TranslationBlocks U (withPhysicalMomenta B)

def DerivativeBlockReconstructionStatement : Prop :=
  SobolevTranslationDerivativeStatement →
  ∀ N L a (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (B : EnergyBlocks N L a),
    IsTranslation U → TranslationCommutes a U →
    SpectralBlocks B → MomentumDerivatives (withPhysicalMomenta B)

def MomentumEnergyStatement : Prop :=
  ∀ N L a (B : EnergyBlocks N L a), SpectralBlocks B → MomentumDerivatives B →
    MomentumEnergyBound B

def MomentumPackageStatement : Prop :=
  ∀ N, 0 < N → ∀ L a, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ U, IsTranslation U → TranslationCommutes a U →
      ∃ B : EnergyBlocks N L a, SpectralBlocks B ∧ HermitianMomenta B ∧
        TranslationBlocks U B ∧ MomentumDerivatives B ∧ MomentumEnergyBound B

theorem spectralBlocks_withPhysicalMomenta {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) :
    SpectralBlocks (withPhysicalMomenta B) := hB

theorem restrictedGeneratorDerivative : RestrictedGeneratorDerivativeStatement := by
  intro hs N L a U B hU hB k b i j
  have hS := hs N L a U hU (B.vector k j) (hB.2.2.1 k j) b
  have h := (hasDerivAt_const (0 : ℝ) (scalar (B.vector k i))).inner ℂ hS
  simp only [inner_zero_left, add_zero] at h
  convert! h using 1
  all_goals simp [physicalMomentum, inner_smul_right, inner_neg_right, ← mul_assoc]

theorem momentumPackage
    (hspec : TorusMinmaxSpectrumStatement) (hheat : TorusHeatTraceStatement)
    (hmult : EnergyMultiplicityStatement) (henum : GroupedSpectralEnumerationStatement)
    (hsob : SobolevTranslationDerivativeStatement) (hrep : RestrictedTranslationMatrixStatement)
    (hgen : RestrictedGeneratorDerivativeStatement) (hherm : FiniteGeneratorHermitianStatement)
    (hcomm : FiniteGeneratorCommuteStatement) (hexp : FiniteGeneratorExponentialStatement)
    (hrecon : GeneratorBlockReconstructionStatement) (hdiff : DerivativeBlockReconstructionStatement)
    (henergy : MomentumEnergyStatement) : MomentumPackageStatement := by
  intro N hN L a ha hne U hU hUC
  obtain ⟨B, hB⟩ := henum hspec hmult hheat N hN L a ha hne
  have hr := hrep N L a U B hU hUC hB
  have hg := hgen hsob N L a U B hU hB
  have hc := fun k => hcomm _ _ _ (hr k) (hg k)
  have hh : HermitianMomenta (withPhysicalMomenta B) :=
    ⟨fun k => hherm _ _ _ (hr k) (hg k), hc⟩
  have ht := hrecon N L a U B hU hUC hB
    (fun k => hexp _ _ _ (hr k) (hg k) (hc k))
  have hd := hdiff hsob N L a U B hU hUC hB
  have hs := spectralBlocks_withPhysicalMomenta B hB
  exact ⟨withPhysicalMomenta B, hs, hh, ht, hd, henergy N L a _ hs hd⟩

end SFLean.Full.Response
