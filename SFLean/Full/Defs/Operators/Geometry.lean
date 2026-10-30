module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

/-! Named laws and the physical configuration sets. The periodic metric is Euclidean. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

abbrev Length := {L : ℝ // 0 < L}
abbrev Temperature := {T : ℝ // 0 < T}
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev Direction (N : ℕ) := Fin N × Fin 3
abbrev Torus (L : Length) := Fin 3 → AddCircle L.val
abbrev Configuration (N : ℕ) (L : Length) := Fin N → Torus L
abbrev Lift (N : ℕ) := Fin N → Fin 3 → ℝ
abbrev Ambient (N : ℕ) := EuclideanSpace ℝ (Direction N)

def realLebesgue : Measure ℝ := (stdOrthonormalBasis ℝ ℝ).toBasis.addHaar

def circleLaw (L : Length) : Measure (AddCircle L.val) :=
  (realLebesgue.restrict (Ico 0 L.val)).map (fun x : ℝ => (x : AddCircle L.val))

def torusLaw (N : ℕ) (L : Length) : Measure (Configuration N L) :=
  Measure.pi (fun _ => Measure.pi (fun _ => circleLaw L))

def ambientLaw (N : ℕ) : Measure (Ambient N) :=
  (EuclideanSpace.basisFun (Direction N) ℝ).toBasis.addHaar

def torusDistance (L : Length) (x y : Torus L) : ℝ :=
  Real.sqrt (∑ c : Fin 3, dist (x c) (y c) ^ 2)

def torusAllowed (N : ℕ) (L : Length) (a : ℝ) : Set (Configuration N L) :=
  {X | ∀ i j, i ≠ j → a < torusDistance L (X i) (X j)}

def project (N : ℕ) (L : Length) (X : Lift N) : Configuration N L :=
  fun i c => (X i c : AddCircle L.val)

def representative (N : ℕ) (L : Length) (X : Configuration N L) : Lift N :=
  fun i c => (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (X i c)).val

def torusPermute {N : ℕ} {L : Length} (σ : Equiv.Perm (Fin N))
    (X : Configuration N L) : Configuration N L := fun i => X (σ i)

def position {N : ℕ} (X : Ambient N) (j : Fin N) : R3 :=
  WithLp.toLp 2 (fun c => X (j, c))

def ambientPermute {N : ℕ} (σ : Equiv.Perm (Fin N)) (X : Ambient N) : Ambient N :=
  WithLp.toLp 2 (fun p => X (σ p.1, p.2))

def dilate (L : Length) (Ω : Set R3) : Set R3 := (fun x : R3 => L.val • x) '' Ω

def containerAllowed (N : ℕ) (U : Set R3) (a : ℝ) : Set (Ambient N) :=
  {X | (∀ j, position X j ∈ U) ∧
    ∀ i j, i ≠ j → a < dist (position X i) (position X j)}

def cross3 (v w : R3) : R3 := WithLp.toLp 2 (crossProduct v w)

abbrev TorusL2 (N : ℕ) (L : Length) := Lp ℂ 2 (torusLaw N L)
abbrev ContainerL2 (N : ℕ) := Lp ℂ 2 (ambientLaw N)

def torusPhysical (N : ℕ) (L : Length) (a : ℝ) : Set (TorusL2 N L) :=
  {f | (∀ᵐ X ∂torusLaw N L, X ∉ torusAllowed N L a → f X = 0) ∧
    ∀ σ : Equiv.Perm (Fin N),
      (fun X => f (torusPermute σ X)) =ᵐ[torusLaw N L] f}

def containerPhysical (N : ℕ) (U : Set R3) (a : ℝ) : Set (ContainerL2 N) :=
  {f | (∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → f X = 0) ∧
    ∀ σ : Equiv.Perm (Fin N),
      (fun X => f (ambientPermute σ X)) =ᵐ[ambientLaw N] f}

end SFLean.Full.Operators
