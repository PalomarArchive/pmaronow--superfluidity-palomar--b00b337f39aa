module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Multiset.Filter

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Vocabulary for Chapters 1, 3 and 4, manuscript edaf382.
All physical laws and estimates are separate propositions. Real observables use Euclidean space.
Functions involving division are used only under the positivity conditions in the contracts.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SFLean.Normal

/-- Equation (3.18) (`eq:id-winding`): integer winding coordinates. -/
abbrev Z3 := Fin 3 → ℤ
/-- Equation (3.24) (`eq:id-var-bound`): Euclidean real three-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)
/-- Equation (3.23) (`eq:id-mgf`): real linear functional of integer winding. -/
def dot (t : R3) (w : Z3) : ℝ := ∑ i, t i * (w i : ℝ)
/-- Equation (3.24) (`eq:id-var-bound`): Euclidean squared length, in coordinates. -/
def sqNorm (t : R3) : ℝ := ∑ i, t i ^ 2
/-- Lemma 4.3 (`lem:normal-sectors`): squared length of an integer winding. -/
def zsq (k : Z3) : ℝ := ∑ i, (k i : ℝ) ^ 2
/-- Theorem 4.5 (`thm:normal-finite`): Euclidean length of an integer winding. -/
def eucl (k : Z3) : ℝ := Real.sqrt (zsq k)
/-- Equation (3.18) (`eq:id-winding`): integer coordinates viewed in Euclidean space. -/
def realWind (w : Z3) : R3 := WithLp.toLp 2 (fun i => (w i : ℝ))
/-- Chapter 4 (`sec:normal`): thermal wavelength, for positive inverse temperature. -/
def lam (β : ℝ) : ℝ := Real.sqrt (4 * Real.pi * β)
/-- Lemma 4.3(i) (`lem:normal-sectors`): heat density at squared distance x2, for t positive. -/
def heat (t x2 : ℝ) : ℝ := (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-x2 / (4 * t))
/-- Equation (3.25) (`eq:id-sigma`): density in a box of positive side L. -/
def rhoL (N : ℕ) (L : ℝ) : ℝ := (N : ℝ) / L ^ 3
/-- Equation (4.1) (`eq:normal-fugacity`): excluded fraction, for L positive. -/
def epsEx (N : ℕ) (L a : ℝ) : ℝ := 36 * Real.pi * rhoL N L * a ^ 3
/-- Lemma 4.1 (`lem:normal-ratio`): insertion fraction for j at least one and L positive. -/
def epsJ (j : ℕ) (L a : ℝ) : ℝ := 36 * Real.pi * ((j : ℝ) - 1) * a ^ 3 / L ^ 3
/-- Equation (4.1) (`eq:normal-fugacity`): activity; used for epsEx less than one. -/
def fug (N : ℕ) (L a β : ℝ) : ℝ :=
  rhoL N L * lam β ^ 3 / (1 - epsEx N L a) *
    Real.exp (152 * Real.pi / 3 * (β * rhoL N L * a / (1 - epsEx N L a)))
/-- Chapter 4 (`sec:normal`): decay rate; used for positive activity less than one and β positive. -/
def gammaStar (N : ℕ) (L a β : ℝ) : ℝ :=
  Real.sqrt (Real.log (1 / fug N L a β) / (2 * β))
/-- Equation (3.25) (`eq:id-sigma`): variance proxy, for L positive. -/
def sigmaSq (N : ℕ) (L β : ℝ) : ℝ := 2 * β * (N : ℝ) / L ^ 2

/-- Definitions 3.7 and 3.2 (`def:id-path-measure`, `def:id-superfluid-fraction`):
data of the canonical torus gas. Parameter order is always N,L,a,β (fs uses T last).
No physical property is a field of this record. -/
structure TorusGas where
  /-- Definition 3.7 (`def:id-path-measure`): common sample carrier for the family. -/
  Ω : Type
  /-- Definition 3.7 (`def:id-path-measure`): measurable structure of the sample carrier. -/
  [mΩ : MeasurableSpace Ω]
  /-- Equation (3.1) (`eq:id-domains`): nonempty configuration domain at N,L,a. -/
  adm : ℕ → ℝ → ℝ → Prop
  /-- Lemma 3.1 (`lem:id-trace`): real partition function Z_N(L,a,β). -/
  Z : ℕ → ℝ → ℝ → ℝ → ℝ
  /-- Definition 3.7 (`def:id-path-measure`): Bose path law μ_N,L,a,β. -/
  μ : ℕ → ℝ → ℝ → ℝ → Measure Ω
  /-- Equation (3.18) (`eq:id-winding`): integer winding vector under that law. -/
  W : ℕ → ℝ → ℝ → ℝ → Ω → Z3
  /-- Definition 3.2 (`def:id-superfluid-fraction`): superfluid response, temperature last. -/
  fs : ℕ → ℝ → ℝ → ℝ → ℝ
  /-- Lemma 4.2 (`lem:normal-cycles`): closed loops of duration mβ on the torus. -/
  Loop : ℕ → ℝ → ℝ → Type
  /-- Lemma 4.2 (`lem:normal-cycles`): measurable structure of those loops. -/
  [mLoop : ∀ m L β, MeasurableSpace (Loop m L β)]
  /-- Lemma 4.3 (`lem:normal-sectors`): lifted loop displacement divided by L. -/
  loopWind : ∀ m L β, Loop m L β → Z3
  /-- Lemma 4.3(i) (`lem:normal-sectors`): integrated bridge law over its base point. -/
  bridge : ∀ m L β, Measure (Loop m L β)
  /-- Lemma 4.2 (`lem:normal-cycles`): cycle worldlines, with multiplicity and length. -/
  cycles : ∀ (N : ℕ) (L a β : ℝ), Ω → Multiset (Σ m : ℕ, Loop m L β)

attribute [instance] TorusGas.mΩ TorusGas.mLoop

/-- Chapter 3 (`sec:identities`): positive parameters, at least one particle, nonempty domain. -/
def Std (G : TorusGas) (N : ℕ) (L a β : ℝ) : Prop :=
  1 ≤ N ∧ 0 < L ∧ 0 < a ∧ 0 < β ∧ G.adm N L a
/-- Equation (3.32) (`eq:id-pc`): W₁ is coordinate 0, converted to a real variable. -/
def W1 (G : TorusGas) (N : ℕ) (L a β : ℝ) (ω : G.Ω) : ℝ := (G.W N L a β ω 0 : ℝ)
/-- Theorem 4.5(a) (`thm:normal-finite`): count of cycles with nonzero loop winding. -/
def windingCount (G : TorusGas) (N : ℕ) (L a β : ℝ) (ω : G.Ω) : ℕ :=
  ((G.cycles N L a β ω).filter (fun c => G.loopWind c.1 L β c.2 ≠ 0)).card
/-- Theorem 4.5 (`thm:normal-finite`): explicit finite-box majorant P_*. -/
def pStar (N : ℕ) (L a β : ℝ) : ℝ :=
  190 * (L / lam β) ^ 3 * Real.exp (-(gammaStar N L a β * L))
/-- Equation (1.11) (`eq:intro-Tstar`): D_ρ, used for 0 < ρa³ < α₀³. -/
def dRho (α0 a ρ : ℝ) : ℝ := α0 ^ (3 / 2 : ℝ) * (ρ * a ^ 3) ^ (-(1 / 2 : ℝ))
/-- Equation (1.11) (`eq:intro-Tstar`): low-temperature scale, used when dRho exceeds one. -/
def Tstar (κT α0 a ρ : ℝ) : ℝ := κT * ρ * a / Real.log (dRho α0 a ρ)
/-- Theorem 1.5 (`thm:main-normal`): high-temperature threshold for positive ε,ρ. -/
def tHi (ε ρ : ℝ) : ℝ := (1 + ε) * 4 * Real.pi * ρ ^ (2 / 3 : ℝ)
/-- Corollary 1.4 (`cor:main-winding-scaling`): winding rescaled by sqrt(βρL). -/
def scaledWind (G : TorusGas) (N : ℕ) (L a β ρ : ℝ) (ω : G.Ω) : R3 :=
  (Real.sqrt (β * ρ * L))⁻¹ • realWind (G.W N L a β ω)
/-- Corollary 1.4 (`cor:main-winding-scaling`): real scalar product in coordinates. -/
def rdot (u x : R3) : ℝ := ∑ i, u i * x i

end SFLean.Normal
