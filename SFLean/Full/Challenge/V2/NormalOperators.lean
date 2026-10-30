module

public import SFLean.Full.Challenge.V2.NormalPaths
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

/-! Definition companion of the independent comparison entry.
Gaussian-series construction: openai/math@1581d4cb, Apache-2.0. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Challenge.V2.Normal

namespace Operators

abbrev Length := {L : ℝ // 0 < L}

abbrev Temperature := {T : ℝ // 0 < T}

abbrev R3 := EuclideanSpace ℝ (Fin 3)

abbrev Direction (N : ℕ) := Fin N × Fin 3

abbrev Torus (L : Length) := Fin 3 → AddCircle L.val

abbrev Configuration (N : ℕ) (L : Length) := Fin N → Torus L

abbrev Lift (N : ℕ) := Fin N → Fin 3 → ℝ

def realLebesgue : Measure ℝ := (stdOrthonormalBasis ℝ ℝ).toBasis.addHaar

def circleLaw (L : Length) : Measure (AddCircle L.val) :=
  (realLebesgue.restrict (Ico 0 L.val)).map (fun x : ℝ => (x : AddCircle L.val))

def torusLaw (N : ℕ) (L : Length) : Measure (Configuration N L) :=
  Measure.pi (fun _ => Measure.pi (fun _ => circleLaw L))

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

abbrev TorusL2 (N : ℕ) (L : Length) := Lp ℂ 2 (torusLaw N L)

/-- Restriction and zero extension identify this supported ambient L2 carrier
with the symmetric L2 space on the configuration domain. The jet closure
uses the full function-and-gradient norm of symmetric H1_0. -/
def torusPhysical (N : ℕ) (L : Length) (a : ℝ) : Set (TorusL2 N L) :=
  {f | (∀ᵐ X ∂torusLaw N L, X ∉ torusAllowed N L a → f X = 0) ∧
    ∀ σ : Equiv.Perm (Fin N),
      (fun X => f (torusPermute σ X)) =ᵐ[torusLaw N L] f}

abbrev FormJet (H : Type*) (ι : Type*) := PiLp 2 (fun _ : Option ι => H)

section Jet
variable {H ι : Type*}

def scalar (u : FormJet H ι) : H := u.ofLp none

def gradient (u : FormJet H ι) (p : ι) : H := u.ofLp (some p)

def makeJet (f : H) (g : ι → H) : FormJet H ι :=
  WithLp.toLp 2 (fun p => p.elim f g)

end Jet

abbrev TorusJet (N : ℕ) (L : Length) := FormJet (TorusL2 N L) (Direction N)

def torusDerivative (N : ℕ) (L : Length) (f : Configuration N L → ℂ)
    (p : Direction N) (X : Configuration N L) : ℂ :=
  fderiv ℝ (fun Y : Lift N => f (project N L Y)) (representative N L X)
    (Pi.single p.1 (Pi.single p.2 1))

def torusSmoothJets (N : ℕ) (L : Length) (a : ℝ) : Set (TorusJet N L) :=
  {u | ∃ f : Configuration N L → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lift N => f (project N L Y)) ∧
    HasCompactSupport f ∧ tsupport f ⊆ torusAllowed N L a ∧
    (∀ (σ : Equiv.Perm (Fin N)) X, f (torusPermute σ X) = f X) ∧
    ∃ hf : MemLp f 2 (torusLaw N L),
    ∃ hg : ∀ p, MemLp (torusDerivative N L f p) 2 (torusLaw N L),
      u = makeJet (hf.toLp f) (fun p => (hg p).toLp (torusDerivative N L f p))}

def torusFormDomain (N : ℕ) (L : Length) (a : ℝ) : Set (TorusJet N L) :=
  closure (torusSmoothJets N L a)

section AbstractForm
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

abbrev physicalSpace (D : Set (FormJet H ι)) : Submodule ℂ H :=
  (Submodule.span ℂ (scalar '' D)).topologicalClosure

def kinetic (u : FormJet H ι) : ℝ := ∑ p, ‖gradient u p‖ ^ 2

def kineticPair (v u : FormJet H ι) : ℂ :=
  ∑ p, inner ℂ (gradient v p) (gradient u p)

def weakGraph (D : Set (FormJet H ι)) (q : FormJet H ι → FormJet H ι → ℂ) :
    Set (physicalSpace D × physicalSpace D) :=
  {z | ∃ u ∈ D, scalar u = (z.1 : H) ∧
    ∀ v ∈ D, q v u = inner ℂ (scalar v) (z.2 : H)}

def IsClosedForm (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ) : Prop :=
  IsClosed D ∧ (∃ Q : Submodule ℂ (FormJet H ι), (Q : Set _) = D) ∧
  Set.InjOn scalar D ∧ ∃ c A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ u ∈ D,
    0 ≤ q u + c * ‖scalar u‖ ^ 2 ∧
    ‖u‖ ^ 2 ≤ A * (q u + c * ‖scalar u‖ ^ 2) ∧
    q u + c * ‖scalar u‖ ^ 2 ≤ B * ‖u‖ ^ 2

def HasSelfAdjointOperator (D : Set (FormJet H ι))
    (q : FormJet H ι → FormJet H ι → ℂ) : Prop :=
  ∃ A : physicalSpace D →ₗ.[ℂ] physicalSpace D,
    IsSelfAdjoint A ∧ (A.graph : Set _) = weakGraph D q

def HasCompactResolvent (D : Set (FormJet H ι))
    (q : FormJet H ι → FormJet H ι → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ R : physicalSpace D →L[ℂ] physicalSpace D,
    IsCompactOperator R ∧ ∀ f : physicalSpace D, ∃ u ∈ D,
      scalar u = (R f : H) ∧ ∀ v ∈ D,
        q v u + (c : ℂ) * inner ℂ (scalar v) (scalar u) =
          inner ℂ (scalar v) (f : H)

end AbstractForm

def twistedPair {N : ℕ} {L : Length} (ϑ : R3) (v u : TorusJet N L) : ℂ :=
  ∑ p : Direction N, inner ℂ
    ((-Complex.I) • gradient v p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar v)
    ((-Complex.I) • gradient u p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar u)

def twisted {N : ℕ} {L : Length} (ϑ : R3) (u : TorusJet N L) : ℝ :=
  ∑ p : Direction N,
    ‖(-Complex.I) • gradient u p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar u‖ ^ 2

def axialTwist (θ : ℝ) : R3 := WithLp.toLp 2 (fun c => if c = 0 then θ else 0)

def torusHamiltonianGraph (N : ℕ) (L : Length) (a : ℝ) (ϑ : R3) :=
  weakGraph (torusFormDomain N L a) (twistedPair ϑ)

section Minmax
variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]

def levelSup (s : J → H) (q : J → ℝ) (E : Submodule ℂ J) : EReal :=
  sSup {r | ∃ u : J, u ∈ E ∧ ‖s u‖ = 1 ∧ r = (q u : EReal)}

def minmax (s : J → H) (D : Set J) (q : J → ℝ) (k : ℕ) : EReal :=
  sInf {r | ∃ E : Submodule ℂ J, FiniteDimensional ℂ E ∧
    Module.finrank ℂ E = k + 1 ∧ (E : Set J) ⊆ D ∧ r = levelSup s q E}

def finiteLevels (s : J → H) (D : Set J) (q : J → ℝ) : Prop :=
  ∀ k, minmax s D q k ≠ ⊥ ∧ minmax s D q k ≠ ⊤

end Minmax

def heatWeight (t : ℝ) (e : EReal) : ℝ≥0∞ := by
  classical
  exact if e = ⊤ then 0 else if e = ⊥ then ⊤ else
    ENNReal.ofReal (Real.exp (-t * e.toReal))

section Heat
variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]

def heatSum (s : J → H) (D : Set J) (q : J → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, heatWeight t (minmax s D q k)

def partition (s : J → H) (D : Set J) (q : J → ℝ) (T : Temperature) : ℝ≥0∞ :=
  heatSum s D q T.val⁻¹

end Heat

def freeEnergy (T : Temperature) (Z : ℝ≥0∞) : ℝ := by
  classical
  exact if Z ≠ 0 ∧ Z ≠ ⊤ then -T.val * Real.log Z.toReal else 0

section Eigenfamilies
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

def IsEigenfamily (D : Set (FormJet H ι))
    (b : FormJet H ι → FormJet H ι → ℂ) (eigenvalues : ℕ → ℝ)
    (u : ℕ → FormJet H ι) : Prop :=
  (∀ k, u k ∈ D) ∧ Orthonormal ℂ (fun k => scalar (u k)) ∧
  (Submodule.span ℂ (Set.range (fun k => scalar (u k)))).topologicalClosure =
    physicalSpace D ∧ Monotone eigenvalues ∧
  ∀ k v, v ∈ D → b v (u k) = (eigenvalues k : ℂ) * inner ℂ (scalar v) (scalar (u k))

def IsMinmaxEigenfamily (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ) (u : ℕ → FormJet H ι) : Prop :=
  finiteLevels scalar D q ∧
  IsEigenfamily D b (fun k => (minmax scalar D q k).toReal) u

end Eigenfamilies

def torusPartition (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (ϑ : R3) : ℝ≥0∞ :=
  partition scalar (torusFormDomain N L a) (twisted ϑ) T

def torusFreeEnergyVector (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (ϑ : R3) : ℝ :=
  freeEnergy T (torusPartition N L a T ϑ)

def torusFreeEnergy (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (θ : ℝ) : ℝ :=
  torusFreeEnergyVector N L a T (axialTwist θ)

def superfluidFraction (N : ℕ) (_hN : 0 < N) (L : Length) (a : ℝ) (T : Temperature) : ℝ :=
  L.val ^ 2 / (2 * (N : ℝ)) * deriv (deriv (torusFreeEnergy N L a T)) 0

end Operators

end SFLean.Full.Challenge.V2.Normal
