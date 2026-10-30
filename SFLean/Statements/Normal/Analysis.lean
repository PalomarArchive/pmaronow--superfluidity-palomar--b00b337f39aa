module

public import SFLean.Statements.Normal.Model
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Analysis interfaces for the ported L4 probes. CoordinateLaw.R3 is an internal
coordinate-law carrier; all gas observables in Model and Ch01 use Euclidean space.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace SFLean.Normal

/-- Corollary 3.11 (`cor:id-tails`), scalar integration variable: named real Lebesgue measure.
This is the standard orthonormal-basis Haar construction used by Mathlib on the real line. -/
def realLebesgue : Measure ℝ := (stdOrthonormalBasis ℝ ℝ).toBasis.addHaar

namespace Lattice
/-- Theorem 4.5 proof (`thm:normal-finite`): integer maximum-coordinate radius. -/
def supNorm (k : Z3) : ℕ := Finset.univ.sup fun i => (k i).natAbs
/-- Theorem 4.5 proof (`thm:normal-finite`): cube of radius n. -/
def box (n : ℕ) : Finset Z3 := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n
/-- Theorem 4.5 proof (`thm:normal-finite`): shell at maximum-coordinate radius n. -/
def shell (n : ℕ) : Finset Z3 := (box n).filter (fun k => supNorm k = n)
end Lattice

namespace CoordinateLaw
/-- Corollary 1.4 proof (`cor:main-winding-scaling`): coordinate carrier for the UI lemma. -/
abbrev R3 := Fin 3 → ℝ
/-- Corollary 1.4 proof (`cor:main-winding-scaling`): Euclidean squared length of coordinates. -/
def S (x : R3) : ℝ := ∑ i, x i ^ 2
end CoordinateLaw

end SFLean.Normal
