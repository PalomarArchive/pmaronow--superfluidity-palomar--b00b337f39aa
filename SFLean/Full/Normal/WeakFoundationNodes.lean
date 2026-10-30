module

public import SFLean.Full.Normal.WeakNodes
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-! A second split of the weak finite-minimum leaves into one-dimensional slice statements. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Operators

def coordinateShift (n : ℕ) (L : Length) (Z : Configuration n L) (p : Direction n)
    (t : ℝ) : Configuration n L :=
  Function.update Z p.1 (Function.update (Z p.1) p.2 (Z p.1 p.2 + (t : AddCircle L.val)))

def sliceDerivative (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (p : Direction n) (Z : Configuration n L) : ℂ :=
  deriv (fun t => f (coordinateShift n L Z p t)) 0

def CoordinateSliceStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (f : Configuration n L → ℂ) (K : ℝ≥0), LipschitzWith K f →
    ∀ p, Measurable (sliceDerivative n L f p) ∧
      ∀ᵐ Z ∂torusLaw n L,
        HasDerivAt (fun t => f (coordinateShift n L Z p t)) (sliceDerivative n L f p Z) 0 ∧
        ‖sliceDerivative n L f p Z‖ ≤ K

def CoordinateMemLpStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (f : Configuration n L → ℂ) (K : ℝ≥0), LipschitzWith K f →
    MemLp f 2 (torusLaw n L) ∧ ∀ p, MemLp (sliceDerivative n L f p) 2 (torusLaw n L)

def CoordinateMemLpAssemblyStatement : Prop :=
  TorusVolumeStatement → CoordinateSliceStatement → CoordinateMemLpStatement

def CoordinateIntegrationByPartsStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (f : Configuration n L → ℂ) (K : ℝ≥0), LipschitzWith K f →
    ∀ τ : Configuration n L → ℂ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)) → ∀ p,
      Integrable (fun Z => f Z * torusDerivative n L τ p Z) (torusLaw n L) ∧
      Integrable (fun Z => sliceDerivative n L f p Z * τ Z) (torusLaw n L) ∧
      (∫ Z, f Z * torusDerivative n L τ p Z ∂torusLaw n L) =
        -(∫ Z, sliceDerivative n L f p Z * τ Z ∂torusLaw n L)

def LipschitzWeakAssemblyStatement : Prop :=
  CoordinateMemLpStatement → CoordinateIntegrationByPartsStatement → LipschitzWeakGradientStatement

theorem lipschitz_weak_assembly : LipschitzWeakAssemblyStatement := by
  intro hmem hibp n L f K hf
  obtain ⟨hm, hg⟩ := hmem n L f K hf
  refine ⟨fun p => (hg p).toLp (sliceDerivative n L f p), hm, ?_⟩
  intro τ hτ p
  obtain ⟨hi, hj, he⟩ := hibp n L f K hf τ hτ p
  have hae : (fun Z => (hg p).toLp (sliceDerivative n L f p) Z * τ Z) =ᵐ[torusLaw n L]
      (fun Z => sliceDerivative n L f p Z * τ Z) := by
    filter_upwards [MemLp.coeFn_toLp (hg p)] with Z hZ
    rw [hZ]
  exact ⟨hi, hj.congr hae.symm, he.trans (congrArg Neg.neg (integral_congr_ae hae).symm)⟩

def ScalarLevelSetStatement : Prop :=
  ∀ (f g : ℝ → ℂ) (K C : ℝ≥0), LipschitzWith K f → LipschitzWith C g →
    ∀ᵐ t ∂realLebesgue, f t = g t → deriv f t = deriv g t

def TorusLevelSetAssemblyStatement : Prop :=
  CoordinateSliceStatement → CoordinateMemLpStatement → CoordinateIntegrationByPartsStatement →
    ScalarLevelSetStatement → WeakGradientUniqueStatement → LevelSetWeakGradientStatement

def LocalMinimumDerivativeStatement : Prop :=
  ∀ (m : ℕ) (f : Fin (m + 1) → ℝ → ℝ) (t : ℝ),
    (∀ i, DifferentiableAt ℝ (f i) t) →
    (∀ i j, f i t = f j t → deriv (f i) t = deriv (f j) t) →
    ∃ i, f i t = sInf (Set.range (fun i => f i t)) ∧
      HasDerivAt (fun s => sInf (Set.range (fun i => f i s))) (deriv (f i) t) t

def FiniteMinimumAssemblyStatement : Prop :=
  CoordinateSliceStatement → CoordinateMemLpStatement → CoordinateIntegrationByPartsStatement →
    ScalarLevelSetStatement → LocalMinimumDerivativeStatement → WeakGradientUniqueStatement →
    FiniteMinimumWeakGradientStatement

def singleCutoff (n : ℕ) (L : Length) (a : ℝ) (i : Fin n) : Configuration (n + 1) L → ℂ :=
  fun Z => (cutoff a (torusDistance L (Z 0) (Z i.succ)) : ℂ)

def CutoffShellGradientStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → ∀ i : Fin n,
    ∃ (K : ℝ≥0) (g : Direction (n + 1) → TorusL2 (n + 1) L),
      LipschitzWith K (singleCutoff n L a i) ∧
      HasWeakGradient (n + 1) L (singleCutoff n L a i) g ∧
      ∀ᵐ Z ∂torusLaw (n + 1) L, (∑ p, ‖g p Z‖ ^ 2) ≤
        if 2 * a < torusDistance L (Z 0) (Z i.succ) ∧
          torusDistance L (Z 0) (Z i.succ) < 3 * a then 2 / a ^ 2 else 0

def CutoffAssemblyStatement : Prop :=
  LipschitzWeakGradientStatement → LevelSetWeakGradientStatement →
    FiniteMinimumWeakGradientStatement → WeakGradientUniqueStatement →
      CutoffShellGradientStatement → RawOrbitalWeakStatement ∧ RawGradientBoundStatement

end SFLean.Full.Normal
