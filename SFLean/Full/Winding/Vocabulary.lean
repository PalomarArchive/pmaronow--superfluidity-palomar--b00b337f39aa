module

public import SFLean.Full.Defs.Paths.Observables
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-! Concrete vocabulary shared by the winding targets and their proof nodes. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Winding
open SFLean.Full.Defs.Paths

def Std (N : ℕ) (L : Length) (a : ℝ) : Prop :=
  1 ≤ N ∧ 0 < a ∧ (allowed N L a).Nonempty
def Regularity (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : Prop :=
  partition N L a β ≠ 0 ∧ partition N L a β ≠ ⊤ ∧
  IsProbabilityMeasure (bose N L a β) ∧ Measurable (winding N L) ∧
  MemLp (winding N L) 2 (bose N L a β)
def laplace {α : Type*} [MeasurableSpace α] (μ : Measure α) (X : α → R3) (t : R3) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (inner ℝ t (X x))) ∂μ
def absMoment {α : Type*} [MeasurableSpace α] (μ : Measure α) (X : α → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (|X x| ^ p) ∂μ
def radialMoment {α : Type*} [MeasurableSpace α] (μ : Measure α) (X : α → R3) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖X x‖ ^ p) ∂μ
def directional (N : ℕ) (L : Length) (u : R3) (s : Sample N L) : ℝ :=
  inner ℝ u (winding N L s)
def sigmaSq (N : ℕ) (L : Length) (β : Duration) : ℝ := 2 * β.val * N / L.val ^ 2
def shearVector (L : Length) (β : Duration) (t : R3) : R3 :=
  (2 * β.val / L.val) • t
def gaussianBound (N : ℕ) (L : Length) (β : Duration) (t : R3) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (β.val * N * ‖t‖ ^ 2 / L.val ^ 2))
def latticeShift (L : Length) (v : R3) : Prop :=
  ∃ k : Fin 3 → ℤ, v = L.val • integerVector k
def equalityLattice (L : Length) (β : Duration) (t : R3) : Prop :=
  ∃ k : Fin 3 → ℤ, t = (L.val ^ 2 / (2 * β.val)) • integerVector k
abbrev SignedPermutation := Equiv.Perm (Fin 3) × (Fin 3 → Bool)
def signedAction (S : SignedPermutation) (x : R3) : R3 :=
  WithLp.toLp 2 (fun c => (if S.2 c then -1 else 1 : ℝ) * x (S.1 c))
def windingLaw (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : Measure R3 :=
  (bose N L a β).map (winding N L)
def scaledWinding (N : ℕ) (L : Length) (r : ℝ) (s : Sample N L) : R3 :=
  r • winding N L s
def scaledLaw (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (r : ℝ) : Measure R3 :=
  (bose N L a β).map (scaledWinding N L r)
def weaklyConverges (ν : ℕ → Measure R3) (νInf : Measure R3) : Prop :=
  ∀ f : BoundedContinuousFunction R3 ℝ,
    Tendsto (fun k => ∫ x, f x ∂ν k) atTop (𝓝 (∫ x, f x ∂νInf))
def isotropic (M : Matrix (Fin 3) (Fin 3) ℝ) (v : ℝ) : Prop :=
  ∀ i j, M i j = if i = j then v else 0
def density (N : ℕ) (L : Length) : ℝ := N / L.val ^ 3
def thermodynamic (N : ℕ → ℕ) (L : ℕ → Length) (ρ : ℝ) : Prop :=
  Tendsto N atTop atTop ∧ Tendsto (fun k => (L k).val) atTop atTop ∧
  Tendsto (fun k => density (N k) (L k)) atTop (𝓝 ρ)

end SFLean.Full.Winding
