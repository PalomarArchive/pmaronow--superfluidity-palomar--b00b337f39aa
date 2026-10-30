module

public import SFLean.Full.Normal.GeometryNodes
public import SFLean.Full.Normal.ProjectionSlice

@[expose] public section

/-! Weak-gradient leaves. Equality on tie sets replaces any null-tie assumption. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Operators

def WeakGradientUniqueStatement : Prop :=
  ∀ n L f g h, HasWeakGradient n L f g → HasWeakGradient n L f h → g = h

def LipschitzWeakGradientStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (f : Configuration n L → ℂ) (K : ℝ≥0),
    LipschitzWith K f → ∃ g, HasWeakGradient n L f g

def LevelSetWeakGradientStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (f h : Configuration n L → ℂ) (K C : ℝ≥0) g k,
    LipschitzWith K f → LipschitzWith C h → HasWeakGradient n L f g →
    HasWeakGradient n L h k → ∀ᵐ Z ∂torusLaw n L, f Z = h Z → ∀ p, g p Z = k p Z

def FiniteMinimumWeakGradientStatement : Prop :=
  ∀ (n m : ℕ) (L : Length) (f : Fin (m + 1) → Configuration n L → ℝ)
    (K : Fin (m + 1) → ℝ≥0), (∀ i, LipschitzWith (K i) (f i)) →
    ∀ g : Fin (m + 1) → Direction n → TorusL2 n L,
    (∀ i, HasWeakGradient n L (fun Z => (f i Z : ℂ)) (g i)) →
    ∃ h, HasWeakGradient n L (fun Z => ((sInf (Set.range (fun i => f i Z)) : ℝ) : ℂ)) h ∧
      ∀ᵐ Z ∂torusLaw n L, ∃ i,
        f i Z = sInf (Set.range (fun i => f i Z)) ∧ ∀ p, h p Z = g i p Z

def RawOrbitalWeakStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a →
    HasWeakGradient (n + 1) L (rawFunction n L a) (rawGradient n L a) ∧
    ∃ K : ℝ≥0, LipschitzWith K (rawFunction n L a)

def RawGradientBoundStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a →
    ∀ᵐ Z ∂torusLaw (n + 1) L,
      (∑ p, ‖rawGradient n L a p Z‖ ^ 2) ≤
        2 / (L.val ^ 3 * a ^ 2) *
          ∑ i : Fin n, if 2 * a < torusDistance L (Z 0) (Z i.succ) ∧
            torusDistance L (Z 0) (Z i.succ) < 3 * a then 1 else 0

/-- P:1685: differentiation of a fiber integral, formulated distributionally. -/
def FiberDifferentiationStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (f : Configuration (n + 1) L → ℂ) (K : ℝ≥0) g,
    LipschitzWith K f → HasWeakGradient (n + 1) L f g →
    ∀ p : Direction n,
      HasWeakGradient n L (fun X => ∫ y, f (insert X y) ∂singleLaw L)
        (fun q => asL2 (torusLaw n L)
          (fun X => ∫ y, g (q.1.succ, q.2) (insert X y) ∂singleLaw L)) ∧
      (∀ᵐ X ∂torusLaw n L,
        Integrable (fun y => g (p.1.succ, p.2) (insert X y)) (singleLaw L))

def OrbitalWeakStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → exclusion n L a < 1 →
    HasWeakGradient (n + 1) L (orbitalFunction n L a) (orbitalGradient n L a) ∧
    ∃ K : ℝ≥0, LipschitzWith K (orbitalFunction n L a)

/-- The actual weak derivatives satisfy the normalized-fiber identities, a.e. in X. -/
def NormalizedDerivativeStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → exclusion n L a < 1 →
    ∀ᵐ X ∂torusLaw n L,
      (∀ p : Direction (n + 1),
        MemLp (fun y => rawGradient n L a p (insert X y)) 2 (singleLaw L) ∧
        MemLp (fun y => orbitalGradient n L a p (insert X y)) 2 (singleLaw L)) ∧
      (∀ p : Direction n,
        Integrable (fun y => (orbital n L a X y : ℂ) *
          orbitalGradient n L a (p.1.succ, p.2) (insert X y)) (singleLaw L) ∧
        (∫ y, (orbital n L a X y : ℂ) *
          orbitalGradient n L a (p.1.succ, p.2) (insert X y) ∂singleLaw L) = 0) ∧
      ∀ p : Direction (n + 1),
        (Real.sqrt (orbitalMass n L a X)) ^ 2 *
            (∫ y, ‖orbitalGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L) ≤
          ∫ y, ‖rawGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L

def NormalizationChainStatement : Prop :=
  OrbitalMassStatement → RawOrbitalWeakStatement → FiberDifferentiationStatement →
    WeakGradientUniqueStatement → OrbitalWeakStatement

def FiberNormalizationFormulaStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → exclusion n L a < 1 →
    ∀ᵐ X ∂torusLaw n L,
      (∀ p : Direction (n + 1),
        MemLp (fun y => rawGradient n L a p (insert X y)) 2 (singleLaw L) ∧
        MemLp (fun y => orbitalGradient n L a p (insert X y)) 2 (singleLaw L)) ∧
      ∀ p : Direction (n + 1),
        Integrable (fun y => (orbital n L a X y : ℂ) * rawGradient n L a p (insert X y))
          (singleLaw L) ∧
        ∀ᵐ y ∂singleLaw L,
          (Real.sqrt (orbitalMass n L a X) : ℂ) * orbitalGradient n L a p (insert X y) =
            rawGradient n L a p (insert X y) - (orbital n L a X y : ℂ) *
              (if p.1 = 0 then 0 else
                ∫ z, (orbital n L a X z : ℂ) * rawGradient n L a p (insert X z) ∂singleLaw L)

def RealWeakGradientStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (f : Configuration n L → ℂ) g,
    HasWeakGradient n L f g → (∀ Z, (f Z).im = 0) →
      ∀ᵐ Z ∂torusLaw n L, ∀ p, (g p Z).im = 0

def NormalizationFormulaAssemblyStatement : Prop :=
  OrbitalMassStatement → OrbitalNormalizationStatement → RawOrbitalWeakStatement → OrbitalWeakStatement →
    FiberDifferentiationStatement → WeakGradientUniqueStatement → FiberNormalizationFormulaStatement

def NormalizationProjectionStatement : Prop :=
  OrbitalMassStatement → OrbitalNormalizationStatement → RawOrbitalWeakStatement → OrbitalWeakStatement →
    FiberNormalizationFormulaStatement → RealWeakGradientStatement →
      FiberGradientSumStatement → NormalizedDerivativeStatement

def OrbitalEnergyStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → exclusion n L a < 1 →
    ∀ᵐ X ∂torusLaw n L, orbitalEnergy n L a X ≤ gradientCost n L a

def OrbitalEnergyAssemblyStatement : Prop :=
  OrbitalMassStatement → ShellVolumeStatement → RawGradientBoundStatement →
    NormalizedDerivativeStatement → OrbitalEnergyStatement

end SFLean.Full.Normal
