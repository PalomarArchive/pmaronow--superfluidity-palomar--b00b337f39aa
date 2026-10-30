module

public import SFLean.Full.Defs.Operators.Forms
public import SFLean.Full.Defs.Paths.Gaussian
public import SFLean.Full.Fix2.OP.Paths

@[expose] public section

/-! Concrete coordinate models for the scalar foundation. Laws are unnormalized. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff Classical

namespace SFLean.Full.Contrib.BHYP

abbrev Euclidean (ι : Type) := EuclideanSpace ℝ ι
abbrev Periodic (ι : Type) (L : Operators.Length) := ι → AddCircle L.val

variable (ι : Type) [Fintype ι] [DecidableEq ι]

def euclideanLaw : Measure (Euclidean ι) :=
  (EuclideanSpace.basisFun ι ℝ).toBasis.addHaar

def periodicLaw (L : Operators.Length) : Measure (Periodic ι L) :=
  Measure.pi (fun _ => Operators.circleLaw L)

def periodicProject (L : Operators.Length) (x : ι → ℝ) : Periodic ι L :=
  fun i => (x i : AddCircle L.val)

def periodicRepresentative (L : Operators.Length) (x : Periodic ι L) : ι → ℝ :=
  fun i => (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (x i)).val

abbrev EuclideanL2 := Lp ℂ 2 (euclideanLaw ι)
abbrev PeriodicL2 (L : Operators.Length) := Lp ℂ 2 (periodicLaw ι L)

def euclideanDerivative (f : Euclidean ι → ℂ) (i : ι) (x : Euclidean ι) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i)

def periodicDerivative (L : Operators.Length) (f : Periodic ι L → ℂ)
    (i : ι) (x : Periodic ι L) : ℂ :=
  fderiv ℝ (fun y => f (periodicProject ι L y))
    (periodicRepresentative ι L x) (Pi.single i 1)

/-- Full labelled compact smooth core; no permutation constraint. -/
def euclideanSmoothJets (G : Set (Euclidean ι)) :
    Set (Operators.FormJet (EuclideanL2 ι) ι) :=
  {u | ∃ f : Euclidean ι → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ G ∧ ∃ hf : MemLp f 2 (euclideanLaw ι),
    ∃ hg : ∀ i, MemLp (euclideanDerivative ι f i) 2 (euclideanLaw ι),
      u = Operators.makeJet (hf.toLp f)
        (fun i => (hg i).toLp (euclideanDerivative ι f i))}

/-- Smoothness is checked on the periodic lift; support is compact inside the open set. -/
def periodicSmoothJets (L : Operators.Length) (G : Set (Periodic ι L)) :
    Set (Operators.FormJet (PeriodicL2 ι L) ι) :=
  {u | ∃ f : Periodic ι L → ℂ,
    ContDiff ℝ ∞ (fun x => f (periodicProject ι L x)) ∧ HasCompactSupport f ∧
    tsupport f ⊆ G ∧ ∃ hf : MemLp f 2 (periodicLaw ι L),
    ∃ hg : ∀ i, MemLp (periodicDerivative ι L f i) 2 (periodicLaw ι L),
      u = Operators.makeJet (hf.toLp f)
        (fun i => (hg i).toLp (periodicDerivative ι L f i))}

def euclideanFormDomain (G : Set (Euclidean ι)) := closure (euclideanSmoothJets ι G)
def periodicFormDomain (L : Operators.Length) (G : Set (Periodic ι L)) :=
  closure (periodicSmoothJets ι L G)

/-- The scalar pinned bridge is the campaign's Gaussian-series bridge, of variance one. -/
def bridgeNoiseLaw : Measure (ι → Defs.Paths.Noise) :=
  Measure.pi (fun _ => Defs.Paths.noiseLaw)

/-- Physical coordinate covariance is 2 κᵢ t (min(s,r) - sr), for s,r in [0,1]. -/
def bridgePoint (κ : ι → ℝ) (t : Defs.Paths.Duration) (x y : Euclidean ι)
    (noise : ι → Defs.Paths.Noise) (s : Defs.Paths.Time) : Euclidean ι :=
  WithLp.toLp 2 (fun i => x i + s.val * (y i - x i) +
    Real.sqrt (2 * κ i * t.val) * Defs.Paths.bridge (noise i) s)

def gaussianDensity (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (x y : Euclidean ι) : ℝ :=
  ∏ i, Real.rpow (4 * Real.pi * κ i * t.val) (-1 / 2 : ℝ) *
    Real.exp (-(y i - x i)^2 / (4 * κ i * t.val))

/-- Survival uses every time, including endpoints; potentials use physical time t ds. -/
def pathWeight {X : Type} (G : Set X) (V : X → ℝ) (t : Defs.Paths.Duration)
    (p : Defs.Paths.Time → X) : ℝ :=
  if ∀ s, p s ∈ G then
    Real.exp (-t.val * ∫ s, V (p s) ∂Fix2.OP.timeLaw) else 0

def euclideanKernel (κ : ι → ℝ) (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) : ℂ :=
  (gaussianDensity ι κ t x y *
    ∫ noise, pathWeight G V t (bridgePoint ι κ t x y noise) ∂bridgeNoiseLaw ι : ℝ)

/-- All endpoint lifts are summed with their Gaussian weights, before taking toReal. -/
def periodicMass (L : Operators.Length) (κ : ι → ℝ) (G : Set (Periodic ι L))
    (V : Periodic ι L → ℝ) (t : Defs.Paths.Duration) (x y : Periodic ι L) : ℝ≥0∞ :=
  let X : Euclidean ι := WithLp.toLp 2 (periodicRepresentative ι L x)
  let Y (k : ι → ℤ) : Euclidean ι :=
    WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val * (k i : ℝ))
  ∑' k : ι → ℤ, ENNReal.ofReal (gaussianDensity ι κ t X (Y k) *
    ∫ noise, pathWeight G V t (fun s =>
      periodicProject ι L (fun i => bridgePoint ι κ t X (Y k) noise s i))
        ∂bridgeNoiseLaw ι)

def periodicKernel (L : Operators.Length) (κ : ι → ℝ) (G : Set (Periodic ι L))
    (V : Periodic ι L → ℝ) (t : Defs.Paths.Duration) (x y : Periodic ι L) : ℂ :=
  if periodicMass ι L κ G V t x y = ⊤ then 0 else
    ((periodicMass ι L κ G V t x y).toReal : ℝ)

end SFLean.Full.Contrib.BHYP
