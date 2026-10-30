module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.Analysis.HardSphere.Model

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Energy

abbrev Point := Fin 3 → ℝ
abbrev Config (j : ℕ) := Fin j → Point
abbrev Direction (j : ℕ) := Fin j × Fin 3

def realLaw : Measure ℝ := (stdOrthonormalBasis ℝ ℝ).toBasis.addHaar

def euclideanLaw : Measure Point := Measure.pi (fun _ => realLaw)

inductive Geometry where
  | torus (L : OAI.HardSphere.Length)
  | container (U : Set Point)

def pointLaw : Geometry → Measure Point
  | .torus L => Measure.pi (fun _ => realLaw.restrict (Ico 0 L.val))
  | .container _ => euclideanLaw

def physicalRegion : Geometry → Set Point
  | .torus _ => univ
  | .container U => U

def size : Geometry → ℝ
  | .torus L => L.val ^ 3
  | .container U => (euclideanLaw U).toReal

def zeroMode : Geometry → ℝ
  | .torus L => (L.val ^ 3)⁻¹
  | .container _ => 0

def geometryValid (g : Geometry) : Prop :=
  (match g with
  | .torus L => ∃ K : ℕ, 100 ≤ K ∧ L.val = K
  | .container U => IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
      euclideanLaw U ≠ 0 ∧ euclideanLaw U ≠ ⊤) ∧ 0 < size g

def distance : Geometry → Point → Point → ℝ
  | .torus L, x, y => OAI.HardSphere.torusDistance L
      (fun c => (x c : AddCircle L.val)) (fun c => (y c : AddCircle L.val))
  | .container _, x, y => Real.sqrt (∑ c, (x c - y c) ^ 2)

def configLaw (g : Geometry) (j : ℕ) : Measure (Config j) :=
  Measure.pi (fun _ => pointLaw g)

def allowed (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) : Set (Config j) :=
  {X | (∀ i, X i ∈ physicalRegion g ∩ O) ∧
    ∀ i k, i ≠ k → r < distance g (X i) (X k)}

def periodic (g : Geometry) (j : ℕ) (f : Config j → ℂ) : Prop :=
  match g with
  | .container _ => True
  | .torus L => ∀ (z : Fin j → Fin 3 → ℤ) X,
      f (fun i c => X i c + L.val * (z i c : ℝ)) = f X

def symmetric (j : ℕ) (f : Config j → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin j)) X, f (fun i => X (π i)) = f X

abbrev Scalar (g : Geometry) (j : ℕ) := Lp ℂ 2 (configLaw g j)
abbrev Jet (g : Geometry) (j : ℕ) := Scalar g j × (Direction j → Scalar g j)

def derivative (j : ℕ) (f : Config j → ℂ) (p : Direction j) (X : Config j) : ℂ :=
  fderiv ℝ f X (Pi.single p.1 (Pi.single p.2 1))

def smoothCore (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point)
    (boson : Bool) : Set (Jet g j) :=
  {u | ∃ f : Config j → ℂ,
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f ∧ periodic g j f ∧
    (match g with | .torus _ => True | .container _ => HasCompactSupport f) ∧
    tsupport f ⊆ allowed g r j O ∧ (boson = true → symmetric j f) ∧
    ∃ hf : MemLp f 2 (configLaw g j),
    ∃ hd : ∀ p, MemLp (derivative j f p) 2 (configLaw g j),
      u = (hf.toLp f, fun p => (hd p).toLp (derivative j f p))}

def formDomain (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point)
    (boson : Bool) : Set (Jet g j) := closure (smoothCore g r j O boson)

def kinetic {g : Geometry} {j : ℕ} (u : Jet g j) : ℝ :=
  ∑ p : Direction j, ‖u.2 p‖ ^ 2

def selectedKinetic {g : Geometry} {j : ℕ} (I : Finset (Fin j))
    (u : Jet g j) : ℝ := ∑ i ∈ I, ∑ c : Fin 3, ‖u.2 (i,c)‖ ^ 2

def nonzeroSector (g : Geometry) (r : ℝ) (j : ℕ) : Prop :=
  ∃ u ∈ formDomain g r j univ true, ‖u.1‖ = 1

structure Parameters where
  geometry : Geometry
  N : ℕ
  alpha : ℝ
  T : ℝ

def density (p : Parameters) : ℝ := (p.N : ℝ) / size p.geometry

def radius (p : Parameters) : ℝ := p.alpha / density p

def parametersValid (p : Parameters) : Prop :=
  geometryValid p.geometry ∧ 0 < p.N ∧ 0 < p.alpha ∧ 0 < p.T ∧ 0 < density p

def ContainerGeometryStatement : Prop :=
  ∀ Omega : Set Point, IsOpen Omega → Bornology.IsBounded Omega → Omega.Nonempty →
    ∀ K : ℝ, 0 < K → geometryValid (.container ((fun x : Point => K • x) '' Omega))

theorem parametersValid_of_geometry (p : Parameters) (hg : geometryValid p.geometry)
    (hN : 0 < p.N) (ha : 0 < p.alpha) (hT : 0 < p.T) : parametersValid p := by
  refine ⟨hg, hN, ha, hT, ?_⟩
  exact div_pos (by exact_mod_cast hN) hg.2

def boundedField (W : Point → ℝ) : Prop :=
  Measurable W ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ W x ∧ W x ≤ M

def smallField (W : Point → ℝ) : Prop :=
  Measurable W ∧ ∀ x, 0 ≤ W x ∧ W x ≤ 1

def particleSum {j : ℕ} (W : Point → ℝ) (X : Config j) : ℝ := ∑ i, W (X i)

def potential {g : Geometry} {j : ℕ} (W : Point → ℝ) (u : Jet g j) : ℝ :=
  ∫ X, particleSum W X * ‖u.1 X‖ ^ 2 ∂configLaw g j

def fieldEnergy {g : Geometry} {j : ℕ} (W : Point → ℝ) (u : Jet g j) : ℝ :=
  kinetic u - potential W u

theorem formDomain_closed (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point)
    (boson : Bool) : IsClosed (formDomain g r j O boson) := isClosed_closure

theorem bosonicDomain_subset_labelled (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) :
    formDomain g r j O true ⊆ formDomain g r j O false := by
  apply closure_mono
  rintro u ⟨f, hsmooth, hper, hcompact, hsupp, _, hf, hd, hu⟩
  exact ⟨f, hsmooth, hper, hcompact, hsupp, by simp, hf, hd, hu⟩

theorem kinetic_nonneg {g : Geometry} {j : ℕ} (u : Jet g j) : 0 ≤ kinetic u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

end SFLean.Full.Thermal.Energy
