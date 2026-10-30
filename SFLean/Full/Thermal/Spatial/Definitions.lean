module

public import SFLean.Full.Thermal.Energy.Comparisons

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Spatial
open Energy

def sitesValid (g : Geometry) (A : Finset Site) : Prop := ∀ v ∈ A, siteValid g v

def interiorSites (g : Geometry) (A : Finset Site) : Prop :=
  sitesValid g A ∧ match g with
  | .torus _ => True
  | .container U => ∀ v ∈ A, ∀ x : Point,
      (∀ c, |x c - (v c : ℝ)| ≤ 1/2) → x ∈ U

def distanceTo (g : Geometry) (A : Finset Site) (x : Point) : ℝ :=
  if A = ∅ then 0 else sInf {d | ∃ v ∈ A, d = distance g x (sitePoint v)}

def scale (p : Parameters) (b : ℝ) : ℝ := b * Real.rpow (density p) (-1/3 : ℝ)

def weightedCount {j : ℕ} (g : Geometry) (A : Finset Site) (X : Config j) : ℝ :=
  if A = ∅ then 0 else ∑ i, Real.exp (-distanceTo g A (X i))

def cellTotal {j : ℕ} (g : Geometry) (A : Finset Site) (X : Config j) : ℝ :=
  ∑ v ∈ A, (cellCount g Finset.univ v X : ℝ)

def localizedClose {j : ℕ} (g : Geometry) (A : Finset Site) (s : ℝ) (X : Config j) : ℝ :=
  ((Finset.univ.filter (fun i => distanceTo g A (X i) ≤ 6 ∧
    ∃ k : Fin j, k ≠ i ∧ distance g (X i) (X k) ≤ 2*s)).card : ℝ)

def closeCount {j : ℕ} (g : Geometry) (v : Site) (s : ℝ) (X : Config j) : ℕ :=
  (Finset.univ.filter (fun i => distance g (X i) (sitePoint v) ≤ 5 ∧
    ∃ k : Fin j, k ≠ i ∧ distance g (X i) (X k) ≤ s)).card

def weightedPairs {j : ℕ} (g : Geometry) (A : Finset Site) (X : Config j) : ℝ :=
  ∑' v : Site, Real.exp (-distanceTo g A (sitePoint v)) *
    (cellCount g Finset.univ v X : ℝ) * ((cellCount g Finset.univ v X : ℝ)-1)

def lowEvent (p : Parameters) (ell : ℝ) (A : Finset Site) : Set (Config p.N) :=
  {X | ∀ v ∈ A, (cellCount p.geometry Finset.univ v X : ℝ) < ell*density p}

def closeEvent (p : Parameters) (theta b : ℝ) (A : Finset Site) : Set (Config p.N) :=
  {X | ∀ v ∈ A, theta*density p ≤ closeCount p.geometry v (scale p b) X}

def lowTail (p : Parameters) (d : ThermalData p.geometry) (ell c : ℝ) (A : Finset Site) : Prop :=
  equilibriumLaw p d (lowEvent p ell A) ≤ ENNReal.ofReal (Real.exp (-c*density p*(A.card : ℝ)))

def closeTail (p : Parameters) (d : ThermalData p.geometry)
    (theta b c : ℝ) (A : Finset Site) : Prop :=
  equilibriumLaw p d (closeEvent p theta b A) ≤
    ENNReal.ofReal (Real.exp (-c*theta*b*Real.rpow (density p) (2/3 : ℝ)*(A.card : ℝ)))

def gradientSq {j : ℕ} (G : Config j → ℝ) (X : Config j) : ℝ :=
  ∑ p : Direction j, ‖fderiv ℝ G X (Pi.single p.1 (Pi.single p.2 1))‖^2

def periodicReal (g : Geometry) (j : ℕ) (G : Config j → ℝ) : Prop :=
  periodic g j (fun X => (G X : ℂ))

def symmetricReal (j : ℕ) (G : Config j → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin j)) X, G (fun i => X (π i)) = G X

def multiplierValid (g : Geometry) (j : ℕ) (G : Config j → ℝ) : Prop :=
  periodicReal g j G ∧ symmetricReal j G ∧
    (∃ L : NNReal, LipschitzWith L G) ∧ (∃ M, ∀ X, |G X| ≤ M)

def tiltMoment (p : Parameters) (d : ThermalData p.geometry) (G : Config p.N → ℝ) : ℝ :=
  ∫ X, Real.exp (2*G X) ∂equilibriumLaw p d

def tiltRelation (p : Parameters) (d : ThermalData p.geometry)
    (G : Config p.N → ℝ) (σ : State p.geometry p.N) : Prop :=
  ∀ᵐ X ∂configLaw p.geometry p.N, ∀ᵐ Y ∂configLaw p.geometry p.N,
    stateKernel σ X Y = (Real.exp (G X) : ℂ) *
      stateKernel (gibbs p d p.N (fun _ => 0)) X Y * (Real.exp (G Y) : ℂ) /
        (tiltMoment p d G : ℂ)

def localPenalty (p : Parameters) (_d : ThermalData p.geometry)
    (b c C : ℝ) (A : Finset Site) : Prop :=
  ∀ J, J ≤ p.N → ∀ W, smallField W → ∀ σ : State p.geometry J,
    stateValid (radius p) univ σ → finiteKinetic σ →
    finiteEntropy σ ∧ Integrable (particleSum W) (positionLaw σ) ∧
    Integrable (weightedCount p.geometry A) (positionLaw σ) ∧
    Integrable (localizedClose p.geometry A (scale p b)) (positionLaw σ) ∧
    p.alpha * (expect σ (weightedCount p.geometry A) +
      c*b⁻¹^3*expect σ (localizedClose p.geometry A (scale p b)) - C*density p*(A.card : ℝ)) ≤
        functional p W σ - freeEnergy p J W

def fieldDensity (p : Parameters) (d : ThermalData p.geometry)
    (C : ℝ) (A : Finset Site) : Prop :=
  ∀ J, J ≤ p.N → ∀ W, smallField W →
    Integrable (cellTotal p.geometry A) (positionLaw (gibbs p d J W)) ∧
    expect (gibbs p d J W) (cellTotal p.geometry A) ≤ C*density p*(A.card : ℝ)

def SpatialMeasurabilityStatement (p : Parameters) : Prop :=
  ∀ j A, sitesValid p.geometry A →
    Measurable (weightedCount (j:=j) p.geometry A) ∧
    Measurable (cellTotal (j:=j) p.geometry A) ∧
    ∀ s, Measurable (localizedClose (j:=j) p.geometry A s) ∧
      ∀ v, Measurable (closeCount (j:=j) p.geometry v s)

end SFLean.Full.Thermal.Spatial
