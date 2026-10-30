module

public import SFLean.Full.Contrib.BHYP.FeynmanKac
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.HFKA

open BHYP

def bufferTime (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

def innerDomain {ι : Type} [Fintype ι] (G : Set (Euclidean ι)) (n : ℕ) :
    Set (Euclidean ι) :=
  Metric.ball 0 ((n : ℝ) + 1) ∩ (Metric.cthickening (bufferTime n) Gᶜ)ᶜ

def diagonalScale {ι : Type} [Fintype ι] (κ : ι → ℝ) (x : Euclidean ι) : Euclidean ι :=
  WithLp.toLp 2 (fun i => Real.sqrt (κ i) * x i)

def scaledDomain {ι : Type} [Fintype ι] (κ : ι → ℝ) (G : Set (Euclidean ι)) :=
  diagonalScale κ ⁻¹' G

def periodicCover (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (G : Set (Periodic ι L)) : Set (Euclidean ι) :=
  {x | periodicProject ι L (fun i => x i) ∈ G}

def euclideanZeroEnergy (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (G : Set (Euclidean ι)) : Prop :=
  KernelEnergyStatement (euclideanLaw ι) (euclideanFormDomain ι G)
    (scalarForm (euclideanLaw ι) κ (fun _ => 0))
    (euclideanKernel ι κ G (fun _ => 0)) 0

def periodicZeroEnergy (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (G : Set (Periodic ι L)) : Prop :=
  KernelEnergyStatement (periodicLaw ι L) (periodicFormDomain ι L G)
    (scalarForm (periodicLaw ι L) κ (fun _ => 0))
    (periodicKernel ι L κ G (fun _ => 0)) 0

def freeIncrementEnergy (ι : Type) [Fintype ι] [DecidableEq ι]
    (t : ℝ) (g : EuclideanL2 ι) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, ENNReal.ofReal (‖g (x + Real.sqrt (2*t) • z) - g x‖^2)
    ∂ProbabilityTheory.stdGaussian (Euclidean ι) ∂euclideanLaw ι

def freeLatticeMass (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (x y : Euclidean ι) : ℝ≥0∞ :=
  ∑' k : ι → ℤ, ENNReal.ofReal (gaussianDensity ι κ t x
    (WithLp.toLp 2 (fun i => y i + L.val * (k i : ℝ))))

end SFLean.Full.Contrib.HFKA
