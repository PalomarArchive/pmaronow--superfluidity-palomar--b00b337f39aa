module

public import SFLean.Full.Thermal.Energy.Kinetic
public import OAI.Analysis.HardSphere.Collisions.LocalInsertion

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Energy

structure Orbital where
  value : Point → ℝ
  bound : ℝ
  cost : ℝ

def orbitalGradient (w : Orbital) (x : Point) : ℝ :=
  ∑ c : Fin 3, ‖fderiv ℝ w.value x (Pi.single c 1)‖ ^ 2

def orbitalValid (g : Geometry) (w : Orbital) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) w.value ∧
  (match g with
  | .torus L => ∀ (z : Fin 3 → ℤ) x,
      w.value (fun c => x c + L.val * (z c : ℝ)) = w.value x
  | .container U => HasCompactSupport w.value ∧ tsupport w.value ⊆ U) ∧
  Integrable (fun x => w.value x ^ 2) (pointLaw g) ∧
  (∫ x, w.value x ^ 2 ∂pointLaw g) = 1 ∧
  0 ≤ w.bound ∧ (∀ x, w.value x ^ 2 ≤ w.bound) ∧
  Integrable (orbitalGradient w) (pointLaw g) ∧
  (∫ x, orbitalGradient w x ∂pointLaw g) ≤ w.cost

def insertionCutoff (r d : ℝ) : ℝ := max 0 (min 1 ((d - 11*r/10) / (9*r/10)))

def rawOrbital {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (X : Config j) (y : Point) : ℝ :=
  w.value y * sInf (insert 1 (Set.range (fun i : Fin j => insertionCutoff r (distance g y (X i)))))

def fiberMass {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital) (X : Config j) : ℝ :=
  ∫ y, rawOrbital g r w X y ^ 2 ∂pointLaw g

def normalizedOrbital {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (X : Config j) (y : Point) : ℝ :=
  rawOrbital g r w X y / max (Real.sqrt (fiberMass g r w X)) (1/2)

def localOccupancy {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital) (X : Config j) : ℕ :=
  (Finset.univ.filter (fun i => ∃ y ∈ tsupport w.value, distance g (X i) y ≤ 2*r)).card

def insertionRelation {g : Geometry} {j : ℕ} (r : ℝ) (w : Orbital)
    (u : Jet g j) (v : Jet g (j+1)) : Prop :=
  ∀ᵐ Y ∂configLaw g (j+1), v.1 Y = u.1 (Fin.tail Y) *
    (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)

def CutoffMassStatement (C : ℝ) : Prop :=
  ∀ g, geometryValid g → ∀ r w, 0 < r → orbitalValid g w → ∀ j k,
    C * w.bound * k * r ^ 3 ≤ 1/4 → ∀ X : Config j, localOccupancy g r w X ≤ k →
      Integrable (fun y => rawOrbital g r w X y ^ 2) (pointLaw g) ∧
      3/4 ≤ fiberMass g r w X

def NormalizationGradientStatement (C : ℝ) : Prop :=
  ∀ g, geometryValid g → ∀ r w, 0 < r → orbitalValid g w → ∀ j k,
    C * w.bound * k * r ^ 3 ≤ 1/4 →
    ∀ᵐ X ∂configLaw g j, localOccupancy g r w X ≤ k →
      Integrable (fun y => normalizedOrbital g r w X y ^ 2) (pointLaw g) ∧
      (∫ y, normalizedOrbital g r w X y ^ 2 ∂pointLaw g) = 1 ∧
      (∀ᵐ y ∂pointLaw g, DifferentiableAt ℝ
        (fun Y : Config (j+1) => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)) (Fin.cons y X)) ∧
      (∀ p : Direction (j+1), Integrable (fun y =>
        ‖derivative (j+1) (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ))
          p (Fin.cons y X)‖ ^ 2) (pointLaw g)) ∧
      ∑ p : Direction (j+1), ∫ y,
        ‖derivative (j+1) (fun Y => (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ))
          p (Fin.cons y X)‖ ^ 2 ∂pointLaw g ≤ C * (w.cost + w.bound*k*r)

def InsertionDomainStatement : Prop :=
  ∀ g, geometryValid g → ∀ r w j (u : Jet g j), 0 < r → orbitalValid g w →
    u ∈ formDomain g r j univ false →
    (∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → 3/4 ≤ fiberMass g r w X) →
    ∃ v ∈ formDomain g r (j+1) univ false, insertionRelation r w u v

def NormalizedInsertionStatement (C : ℝ) : Prop :=
  ∀ g, geometryValid g → ∀ r w j k (u : Jet g j), 0 < r → orbitalValid g w →
    C * w.bound * k * r ^ 3 ≤ 1/4 → u ∈ formDomain g r j univ false →
    (∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → localOccupancy g r w X ≤ k) →
    ∃ v ∈ formDomain g r (j+1) univ false,
      insertionRelation r w u v ∧ ‖v.1‖ = ‖u.1‖ ∧
      kinetic v ≤ kinetic u + C*(w.cost + w.bound*k*r)*‖u.1‖^2 ∧
      (∀ᵐ X ∂configLaw g j,
        Integrable (fun y => ‖v.1 (Fin.cons y X)‖^2) (pointLaw g) ∧
        (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw g) = ‖u.1 X‖^2) ∧
      ((∀ π : Equiv.Perm (Fin j),
          (fun X => u.1 (fun i => X (π i))) =ᵐ[configLaw g j] u.1) →
        ∀ π : Equiv.Perm (Fin j),
        (fun Y => v.1 (Fin.cons (Y 0) (fun i => Fin.tail Y (π i)))) =ᵐ[configLaw g (j+1)] v.1)

def VolumeOrbitalStatement (p : Parameters) : Prop :=
  ∃ w : Orbital, orbitalValid p.geometry w ∧
    w.bound ≤ 2 / size p.geometry ∧ w.cost ≤ 1

def ContainerOrbitalSupplyStatement : Prop :=
  ∀ Ω : Set Point, IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
    ∃ KΩ : ℝ, 1 ≤ KΩ ∧ ∀ K : ℝ, KΩ ≤ K →
      ∃ w : Orbital, orbitalValid (.container ((fun x : Point => K • x) '' Ω)) w ∧
        w.bound ≤ 2 / size (.container ((fun x : Point => K • x) '' Ω)) ∧ w.cost ≤ 1

def NonzeroSectorsStatement (p : Parameters) : Prop :=
  ∀ j, j ≤ 2*p.N → nonzeroSector p.geometry (radius p) j

def RmsSymmetrizationStatement : Prop :=
  ∀ g, geometryValid g → ∀ r j (u : Jet g j),
    u ∈ formDomain g r j univ false →
    ∃ v ∈ formDomain g r j univ true, ‖v.1‖ = ‖u.1‖ ∧ kinetic v ≤ kinetic u ∧
      ∀ᵐ X ∂configLaw g j, ‖v.1 X‖^2 =
        (Nat.factorial j : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin j), ‖u.1 (fun i => X (π i))‖^2

structure FrameData (g : Geometry) (j : ℕ) where
  frequencies : Finset Point
  insertion : Point → Scalar g (j-1) →L[ℂ] Scalar g j

def distinguishedDomain (g : Geometry) (r : ℝ) (n : ℕ) : Set (Jet g (n+1)) :=
  {u | u ∈ formDomain g r (n+1) univ false ∧ ∀ π : Equiv.Perm (Fin n),
    (fun Y => u.1 (Fin.cons (Y 0) (fun i => Fin.tail Y (π i)))) =ᵐ[configLaw g (n+1)] u.1}

def distinguishedPartition (p : Parameters) (j : ℕ) (W : Point → ℝ) : ℝ≥0∞ :=
  if j = 0 then 1 else ∑' k, heatWeight p.T
    (minmaxOn (distinguishedDomain p.geometry (radius p) (j-1)) (fieldEnergy W) k)

def FrameBoundStatement (p : Parameters) (j : ℕ) (f : FrameData p.geometry j)
    (Cframe : ℝ) : Prop :=
  ∀ u : Scalar p.geometry j,
    ∑ k ∈ f.frequencies, ‖(f.insertion k).adjoint u‖^2 ≤ Cframe * ‖u‖^2

def InsertionFrameTraceStatement (p : Parameters) (j : ℕ) (W : Point → ℝ)
    (f : FrameData p.geometry j) (Cins Cframe : ℝ) : Prop :=
  ENNReal.ofReal (f.frequencies.card : ℝ) *
    ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T)) * partition p (j-1) W ≤
      ENNReal.ofReal Cframe * distinguishedPartition p j W

def PositivePermutationStatement (p : Parameters) (j : ℕ) (W : Point → ℝ)
    (_f : FrameData p.geometry j) : Prop :=
  distinguishedPartition p j W ≤ (j : ℝ≥0∞) * partition p j W

def RawIncrementStatement (p : Parameters) (Cins Cf : ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 2*p.N → ∀ W, boundedField W →
    freeEnergy p j W - freeEnergy p (j-1) W ≤
      Cins*p.alpha + 1 + p.T * max (Real.log (Cf*(j : ℝ)/size p.geometry)) 0

end SFLean.Full.Thermal.Energy
