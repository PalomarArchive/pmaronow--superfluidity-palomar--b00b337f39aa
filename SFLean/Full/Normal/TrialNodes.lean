module

public import SFLean.Full.Normal.WeakNodes
public import Mathlib.Topology.Maps.Basic

@[expose] public section

/-! Step 3: the distinguished particle is inserted first; old particles retain Bose symmetry. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Operators

def InsertionMultiplierExtensionStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ)
    (A : TorusJet n L →L[ℂ] TorusJet (n + 1) L),
    (∀ u ∈ torusSmoothJets n L a, A u ∈ distinguishedDomain n L a) →
    ∀ u ∈ torusFormDomain n L a, A u ∈ distinguishedDomain n L a

/-- The closed H¹-domain step of the insertion proof, for any particle number. -/
theorem insertion_multiplier_extension : InsertionMultiplierExtensionStatement := by
  intro n L a A htest u hu
  have hclosed : IsClosed (A ⁻¹' distinguishedDomain n L a) :=
    isClosed_closure.preimage A.continuous
  have hsub : torusFormDomain n L a ⊆ A ⁻¹' distinguishedDomain n L a :=
    closure_minimal htest hclosed
  exact hsub hu

def SmoothClearanceStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a →
    ∀ (f : Configuration n L → ℂ) (Φ : Configuration (n + 1) L → ℂ) (K : ℝ≥0),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => f (project n L Y)) →
    HasCompactSupport f → tsupport f ⊆ torusAllowed n L a →
    (∀ (σ : Equiv.Perm (Fin n)) X, f (torusPermute σ X) = f X) →
    LipschitzWith K Φ →
    (∀ (σ : Equiv.Perm (Fin n)) Z, Φ (oldPermute σ Z) = Φ Z) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ Z, (∃ i : Fin n,
      torusDistance L (Z 0) (Z i.succ) < a + δ) → Φ Z = 0) →
    functionJet (n + 1) L (fun Z => f (tailConfiguration Z) * Φ Z) ∈
      distinguishedDomain n L a

def H1MultiplierStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (Φ : Configuration (n + 1) L → ℂ) (K : ℝ≥0),
    LipschitzWith K Φ → ∃ A : TorusJet n L →L[ℂ] TorusJet (n + 1) L,
      ∀ a u, u ∈ torusFormDomain n L a →
        A u = functionJet (n + 1) L (fun Z => scalar u (tailConfiguration Z) * Φ Z)

def OldSpectrumStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (L : Length) (a : ℝ), 0 < a →
    (torusAllowed n L a).Nonempty →
    IsMinmaxEigenfamily (torusFormDomain n L a) kinetic kineticPair (eigenJet n L a)

def TrialDomainStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (L : Length) (a : ℝ), 0 < a →
    exclusion n L a < 1 → (torusAllowed n L a).Nonempty →
    ∀ k p, trialJet n L a k p ∈ distinguishedDomain n L a ∧
      ‖scalar (trialJet n L a k p)‖ = 1 ∧
      HasWeakGradient (n + 1) L (trialFunction n L a k p)
        (weakGradient (n + 1) L (trialFunction n L a k p))

def CharacterRegularityStatement : Prop :=
  ∀ L p,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift 1 => character L p (project 1 L Y 0)) ∧
    (∀ y, ‖character L p y‖ = 1) ∧
    ∃ K : ℝ≥0, LipschitzWith K (character L p)

def TrialDomainAssemblyStatement : Prop :=
  OldSpectrumStatement → OrbitalNormalizationStatement → OrbitalClearanceStatement →
    OrbitalWeakStatement → CharacterRegularityStatement → SmoothClearanceStatement →
    H1MultiplierStatement → InsertionMultiplierExtensionStatement → TrialDomainStatement

/-- The two product rules hold for the selected weak derivatives, a.e. on the full torus. -/
def TrialProductRuleStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (L : Length) (a : ℝ), 0 < a →
    exclusion n L a < 1 → (torusAllowed n L a).Nonempty → ∀ k p,
    ∀ᵐ Z ∂torusLaw (n + 1) L,
      (∀ q : Direction n,
        gradient (trialJet n L a k p) (q.1.succ, q.2) Z =
          ((orbitalFunction n L a Z) * gradient (eigenJet n L a k) q (tailConfiguration Z) +
            scalar (eigenJet n L a k) (tailConfiguration Z) *
              orbitalGradient n L a (q.1.succ, q.2) Z) * character L p (Z 0)) ∧
      ∀ c : Fin 3,
        gradient (trialJet n L a k p) (0, c) Z =
          scalar (eigenJet n L a k) (tailConfiguration Z) *
            (orbitalGradient n L a (0, c) Z +
              Complex.I * (momentum L p c : ℂ) * orbitalFunction n L a Z) * character L p (Z 0)

def TrialEnergyIdentityStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (L : Length) (a : ℝ), 0 < a →
    exclusion n L a < 1 → (torusAllowed n L a).Nonempty → ∀ k p,
      Integrable (fun X => ‖scalar (eigenJet n L a k) X‖ ^ 2 * orbitalEnergy n L a X)
        (torusLaw n L) ∧
      kinetic (trialJet n L a k p) = kinetic (eigenJet n L a k) + ‖momentum L p‖ ^ 2 +
        ∫ X, ‖scalar (eigenJet n L a k) X‖ ^ 2 * orbitalEnergy n L a X ∂torusLaw n L

def TrialEnergyStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (L : Length) (a : ℝ), 0 < a →
    exclusion n L a < 1 → (torusAllowed n L a).Nonempty → ∀ k p,
      kinetic (trialJet n L a k p) ≤
        (minmax scalar (torusFormDomain n L a) kinetic k).toReal +
          ‖momentum L p‖ ^ 2 + gradientCost n L a

def TrialEnergyExpansionStatement : Prop :=
  OldSpectrumStatement → TrialDomainStatement → OrbitalNormalizationStatement →
    NormalizedDerivativeStatement → OrbitalEnergyStatement → TrialProductRuleStatement →
    TrialEnergyIdentityStatement

def TrialEnergyAssemblyStatement : Prop :=
  OldSpectrumStatement → TrialEnergyIdentityStatement → OrbitalEnergyStatement → TrialEnergyStatement

end SFLean.Full.Normal
