module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

/-!
Concrete trace, entropy, spectral relative entropy, and coordinate marginals.
The real sums are used only together with the finiteness predicates below.
The extended relative entropy includes the zero-eigenvalue support convention.
-/

namespace SFLean.Full.Entropy
noncomputable section
open scoped BigOperators ENNReal ComplexOrder MatrixOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I J : Type*}

def diagonal (b : HilbertBasis I ℂ E) (T : E →L[ℂ] E) (i : I) : ℝ :=
  (inner ℂ (b i) (T (b i))).re

def trace (b : HilbertBasis I ℂ E) (T : E →L[ℂ] E) : ℝ := ∑' i, diagonal b T i

def positiveTrace (b : HilbertBasis I ℂ E) (T : E →L[ℂ] E) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (diagonal b T i)

def Density (b : HilbertBasis I ℂ E) (T : E →L[ℂ] E) : Prop :=
  T.IsPositive ∧ HasSum (diagonal b T) 1

def entropyOp (T : E →L[ℂ] E) : E →L[ℂ] E := cfc Real.negMulLog T

def FiniteEntropy (b : HilbertBasis I ℂ E) (T : E →L[ℂ] E) : Prop :=
  Summable (diagonal b (entropyOp T))

def entropy (b : HilbertBasis I ℂ E) (T : E →L[ℂ] E) : ℝ :=
  trace b (entropyOp T)

def Spectral (b : HilbertBasis I ℂ E) (T : E →L[ℂ] E) (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ i, T (b i) = (p i : ℂ) • b i

/-- Nonnegative scalar relative entropy, including its mass correction. -/
def scalarRelative (p q : ℝ) : ℝ≥0∞ :=
  if p = 0 then ENNReal.ofReal q else
  if q = 0 then ⊤ else ENNReal.ofReal (p * Real.log (p / q) + q - p)

/-- Spectral Umegaki relative entropy. Both spectral decompositions are explicit. -/
def relativeEntropy (b : HilbertBasis I ℂ E) (p : I → ℝ)
    (c : HilbertBasis J ℂ E) (q : J → ℝ) : ℝ≥0∞ :=
  ∑' ij : I × J, ENNReal.ofReal (‖inner ℂ (c ij.2) (b ij.1)‖ ^ 2) *
    scalarRelative (p ij.1) (q ij.2)

/-- Extended trace distance; no conversion of an infinite sum to a real number. -/
def traceDistance (b : HilbertBasis I ℂ E) (T S : E →L[ℂ] E) : ℝ≥0∞ :=
  positiveTrace b (CFC.abs (T - S))

def energy (b : HilbertBasis I ℂ E) (e : I → ℝ) (T : E →L[ℂ] E) : ℝ :=
  ∑' i, e i * diagonal b T i

def FiniteEnergy (b : HilbertBasis I ℂ E) (e : I → ℝ) (T : E →L[ℂ] E) : Prop :=
  Summable (fun i => e i * diagonal b T i)

def partition (e : I → ℝ) (β : ℝ) : ℝ := ∑' i, Real.exp (-β * e i)

def GibbsSpectrum (b : HilbertBasis I ℂ E) (e : I → ℝ) (β : ℝ)
    (T : E →L[ℂ] E) : Prop :=
  ∀ i, T (b i) = ((Real.exp (-β * e i) / partition e β : ℝ) : ℂ) • b i

def mixture {k : ℕ} (w : Fin k → ℝ) (T : Fin k → E →L[ℂ] E) : E →L[ℂ] E :=
  ∑ i, w i • T i

def ProbabilityWeights {k : ℕ} (w : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def classicalRelative {k : ℕ} (p q : Fin k → ℝ) : ℝ≥0∞ :=
  ∑ i, scalarRelative (p i) (q i)

def shannon {k : ℕ} (w : Fin k → ℝ) : ℝ := ∑ i, Real.negMulLog (w i)

abbrev Hilbert (I : Type*) := lp (fun _ : I => ℂ) 2
abbrev Operator (I : Type*) := Hilbert I →L[ℂ] Hilbert I

def coordinateBasis (I : Type*) : HilbertBasis I ℂ (Hilbert I) where
  repr := LinearIsometryEquiv.refl ℂ (Hilbert I)

/-- Matrix coefficients specify the ordinary partial trace uniquely. -/
def Marginal {A B C : Type*} (e : A ≃ B × C) (T : Operator A) (S : Operator B) : Prop :=
  ∀ i j, inner ℂ (coordinateBasis B i) (S (coordinateBasis B j)) =
    ∑' k, inner ℂ (coordinateBasis A (e.symm (i,k)))
      (T (coordinateBasis A (e.symm (j,k))))

def splitBC (A B C : Type*) : ((A × B) × C) ≃ ((B × C) × A) :=
  (Equiv.prodAssoc A B C).trans (Equiv.prodComm A (B × C))

def matrixEntropy {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n ℂ) : ℝ :=
  (cfc Real.negMulLog T).trace.re

def compression {A : Type*} (T : Operator A) {n : Type*} [Fintype n]
    (v : n → A) : Matrix n n ℂ :=
  fun i j => inner ℂ (coordinateBasis A (v i)) (T (coordinateBasis A (v j)))

def normalizedMatrix {n : Type*} [Fintype n] (T : Matrix n n ℂ) : Matrix n n ℂ :=
  (T.trace.re)⁻¹ • T

/-- An explicit finite-rank orthogonal projection, with no selected basis hidden. -/
def coordinateProjection {A : Type*} (s : Finset A) : Operator A :=
  ∑ i ∈ s, InnerProductSpace.rankOne ℂ (coordinateBasis A i) (coordinateBasis A i)

def truncate {A : Type*} (s : Finset A) (T : Operator A) : Operator A :=
  coordinateProjection s * T * coordinateProjection s

def normalizedTruncate {A : Type*} (s : Finset A) (T : Operator A) : Operator A :=
  (trace (coordinateBasis A) (truncate s T))⁻¹ • truncate s T

end
end SFLean.Full.Entropy
