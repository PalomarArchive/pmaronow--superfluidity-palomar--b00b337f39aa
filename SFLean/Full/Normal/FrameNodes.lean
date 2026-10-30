module

public import SFLean.Full.Normal.TrialNodes

@[expose] public section

/-! Step 4 retains every Fourier mode and the factor L³ from the normalized basis. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Operators

def coefficient (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ)
    (u : TorusL2 (n + 1) L) (X : Configuration n L) : ℂ :=
  ∫ y, (orbital n L a X y : ℂ) * star (character L p y) * u (insert X y) ∂singleLaw L

def FiberCoefficientStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (L : Length) (a : ℝ), 0 < a →
    exclusion n L a < 1 → (torusAllowed n L a).Nonempty →
    ∀ u : physicalSpace (distinguishedDomain n L a), ∀ p,
      MemLp (coefficient n L a p (u : TorusL2 (n + 1) L)) 2 (torusLaw n L) ∧
      asL2 (torusLaw n L) (coefficient n L a p (u : TorusL2 (n + 1) L)) ∈
        physicalSpace (torusFormDomain n L a) ∧
      ∀ k, inner ℂ (scalar (trialJet n L a k p)) (u : TorusL2 (n + 1) L) =
        inner ℂ (scalar (eigenJet n L a k))
          (asL2 (torusLaw n L) (coefficient n L a p (u : TorusL2 (n + 1) L)))

def CoefficientParsevalStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (L : Length) (a : ℝ), 0 < a →
    (torusAllowed n L a).Nonempty → ∀ g : physicalSpace (torusFormDomain n L a),
      (∑' k, ENNReal.ofReal (‖inner ℂ (scalar (eigenJet n L a k)) (g : TorusL2 n L)‖ ^ 2)) =
        ENNReal.ofReal (‖(g : TorusL2 n L)‖ ^ 2)

def FourierParsevalStatement : Prop :=
  ∀ (L : Length) (f : Torus L → ℂ), MemLp f 2 (singleLaw L) →
    (∑' p : Fin 3 → ℤ,
      ENNReal.ofReal (‖∫ y, star (character L p y) * f y ∂singleLaw L‖ ^ 2)) =
      ENNReal.ofReal (L.val ^ 3) * ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂singleLaw L

def FrameIdentityStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (L : Length) (a : ℝ), 0 < a →
    exclusion n L a < 1 → (torusAllowed n L a).Nonempty →
    ∀ u : physicalSpace (distinguishedDomain n L a),
      (∑' k, ∑' p : Fin 3 → ℤ,
        ENNReal.ofReal (‖inner ℂ (scalar (trialJet n L a k p)) (u : TorusL2 (n + 1) L)‖ ^ 2)) =
      ENNReal.ofReal (L.val ^ 3) *
        ∫⁻ X, ∫⁻ y, ENNReal.ofReal (orbital n L a X y ^ 2 *
          ‖(u : TorusL2 (n + 1) L) (insert X y)‖ ^ 2) ∂singleLaw L ∂torusLaw n L

def FrameBoundStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (L : Length) (a : ℝ), 0 < a →
    exclusion n L a < 1 → (torusAllowed n L a).Nonempty →
    ∀ u : physicalSpace (distinguishedDomain n L a),
      (∑' k, ∑' p : Fin 3 → ℤ,
        ENNReal.ofReal (‖inner ℂ (scalar (trialJet n L a k p)) (u : TorusL2 (n + 1) L)‖ ^ 2)) ≤
      ENNReal.ofReal (‖(u : TorusL2 (n + 1) L)‖ ^ 2 / (1 - exclusion n L a))

def FrameIdentityAssemblyStatement : Prop :=
  OldSpectrumStatement → FiberCoefficientStatement → CoefficientParsevalStatement →
    FourierParsevalStatement → FrameIdentityStatement

def FrameBoundAssemblyStatement : Prop :=
  FrameIdentityStatement → OrbitalNormalizationStatement → FrameBoundStatement

end SFLean.Full.Normal
