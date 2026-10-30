module

public import SFLean.Full.Challenge.V2.StiffnessPaths

@[expose] public section

/-! Definition companion of the independent comparison entry.
Gaussian-series construction: openai/math@1581d4cb, Apache-2.0. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Challenge.V2.Stiffness

namespace Operators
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
/-- Restriction and zero extension identify this supported ambient L2 carrier
with the symmetric L2 space on the configuration domain. The jet closure
uses the full function-and-gradient norm of symmetric H1_0. -/
def torusPhysical (N : ℕ) (L : Length) (a : ℝ) : Set (TorusL2 N L) :=
  {f | (∀ᵐ X ∂torusLaw N L, X ∉ torusAllowed N L a → f X = 0) ∧
    ∀ σ : Equiv.Perm (Fin N),
      (fun X => f (torusPermute σ X)) =ᵐ[torusLaw N L] f}
def containerPhysical (N : ℕ) (U : Set R3) (a : ℝ) : Set (ContainerL2 N) :=
  {f | (∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → f X = 0) ∧
    ∀ σ : Equiv.Perm (Fin N),
      (fun X => f (ambientPermute σ X)) =ᵐ[ambientLaw N] f}
abbrev FormJet (H : Type*) (ι : Type*) := PiLp 2 (fun _ : Option ι => H)
section Jet
variable {H ι : Type*}
def scalar (u : FormJet H ι) : H := u.ofLp none
def gradient (u : FormJet H ι) (p : ι) : H := u.ofLp (some p)
def makeJet (f : H) (g : ι → H) : FormJet H ι :=
  WithLp.toLp 2 (fun p => p.elim f g)
end Jet
abbrev TorusJet (N : ℕ) (L : Length) := FormJet (TorusL2 N L) (Direction N)
abbrev ContainerJet (N : ℕ) := FormJet (ContainerL2 N) (Direction N)
def torusDerivative (N : ℕ) (L : Length) (f : Configuration N L → ℂ)
    (p : Direction N) (X : Configuration N L) : ℂ :=
  fderiv ℝ (fun Y : Lift N => f (project N L Y)) (representative N L X)
    (Pi.single p.1 (Pi.single p.2 1))
def ambientDerivative (N : ℕ) (f : Ambient N → ℂ) (p : Direction N)
    (X : Ambient N) : ℂ := fderiv ℝ f X (EuclideanSpace.basisFun (Direction N) ℝ p)
def torusSmoothJets (N : ℕ) (L : Length) (a : ℝ) : Set (TorusJet N L) :=
  {u | ∃ f : Configuration N L → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lift N => f (project N L Y)) ∧
    HasCompactSupport f ∧ tsupport f ⊆ torusAllowed N L a ∧
    (∀ (σ : Equiv.Perm (Fin N)) X, f (torusPermute σ X) = f X) ∧
    ∃ hf : MemLp f 2 (torusLaw N L),
    ∃ hg : ∀ p, MemLp (torusDerivative N L f p) 2 (torusLaw N L),
      u = makeJet (hf.toLp f) (fun p => (hg p).toLp (torusDerivative N L f p))}
def containerSmoothJets (N : ℕ) (U : Set R3) (a : ℝ) : Set (ContainerJet N) :=
  {u | ∃ f : Ambient N → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
    tsupport f ⊆ containerAllowed N U a ∧
    (∀ (σ : Equiv.Perm (Fin N)) X, f (ambientPermute σ X) = f X) ∧
    ∃ hf : MemLp f 2 (ambientLaw N),
    ∃ hg : ∀ p, MemLp (ambientDerivative N f p) 2 (ambientLaw N),
      u = makeJet (hf.toLp f) (fun p => (hg p).toLp (ambientDerivative N f p))}
def torusFormDomain (N : ℕ) (L : Length) (a : ℝ) : Set (TorusJet N L) :=
  closure (torusSmoothJets N L a)
def containerFormDomain (N : ℕ) (U : Set R3) (a : ℝ) : Set (ContainerJet N) :=
  closure (containerSmoothJets N U a)
section AbstractForm
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]
abbrev physicalSpace (D : Set (FormJet H ι)) : Submodule ℂ H :=
  (Submodule.span ℂ (scalar '' D)).topologicalClosure
def kinetic (u : FormJet H ι) : ℝ := ∑ p, ‖gradient u p‖ ^ 2
def kineticPair (v u : FormJet H ι) : ℂ :=
  ∑ p, inner ℂ (gradient v p) (gradient u p)
end AbstractForm
def twisted {N : ℕ} {L : Length} (ϑ : R3) (u : TorusJet N L) : ℝ :=
  ∑ p : Direction N,
    ‖(-Complex.I) • gradient u p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar u‖ ^ 2
def axialTwist (θ : ℝ) : R3 := WithLp.toLp 2 (fun c => if c = 0 then θ else 0)
def angularIntegrand {N : ℕ} (n center : R3) (v u : ContainerJet N)
    (X : Ambient N) : ℂ :=
  star (scalar v X) * ∑ p : Direction N,
    ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) *
      (-Complex.I * gradient u p X)
def angularPair {N : ℕ} (n center : R3) (v u : ContainerJet N) : ℂ := by
  classical
  exact if Integrable (angularIntegrand n center v u) (ambientLaw N)
    then ∫ X, angularIntegrand n center v u X ∂ambientLaw N else 0
def rotating {N : ℕ} (n center : R3) (ω : ℝ) (u : ContainerJet N) : ℝ :=
  kinetic u - ω * (angularPair n center u u).re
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
def spectralJets (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ) : ℕ → FormJet H ι := by
  classical
  exact if h : ∃ u, IsMinmaxEigenfamily D q b u then Classical.choose h else fun _ => 0
def spectralWeight (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (T : Temperature) (k : ℕ) : ℝ :=
  Real.exp (-(minmax scalar D q k).toReal / T.val)
end Eigenfamilies
def torusPartition (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (ϑ : R3) : ℝ≥0∞ :=
  partition scalar (torusFormDomain N L a) (twisted ϑ) T
def torusFreeEnergyVector (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (ϑ : R3) : ℝ :=
  freeEnergy T (torusPartition N L a T ϑ)
def torusFreeEnergy (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (θ : ℝ) : ℝ :=
  torusFreeEnergyVector N L a T (axialTwist θ)
def superfluidFraction (N : ℕ) (_hN : 0 < N) (L : Length) (a : ℝ) (T : Temperature) : ℝ :=
  L.val ^ 2 / (2 * (N : ℝ)) * deriv (deriv (torusFreeEnergy N L a T)) 0
def containerPartition (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) (ω : ℝ) : ℝ≥0∞ :=
  partition scalar (containerFormDomain N U a) (rotating n center ω) T
def rotatingFreeEnergy (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) (ω : ℝ) : ℝ :=
  freeEnergy T (containerPartition N U a T n center ω)
def inertia (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature) (n center : R3) : ℝ :=
  -deriv (deriv (rotatingFreeEnergy N U a T n center)) 0
section Multipliers
variable {X : Type*} [MeasurableSpace X]
def multiplicationMoment (μ : Measure X) (b : X → ℝ) (ψ : Lp ℂ 2 μ) : ℝ := by
  classical
  let f := fun x => b x * ‖ψ x‖ ^ 2
  exact if Integrable f μ then ∫ x, f x ∂μ else 0
variable {ι : Type*} [Fintype ι]
def gibbsExpectation (μ : Measure X) (D : Set (FormJet (Lp ℂ 2 μ) ι))
    (q : FormJet (Lp ℂ 2 μ) ι → ℝ)
    (b : FormJet (Lp ℂ 2 μ) ι → FormJet (Lp ℂ 2 μ) ι → ℂ)
    (T : Temperature) (observable : X → ℝ) : ℝ := by
  classical
  let u := spectralJets D q b
  let w := spectralWeight D q T
  let Z := partition scalar D q T
  let terms := fun k => w k * multiplicationMoment μ observable (scalar (u k))
  exact if Z ≠ 0 ∧ Z ≠ ⊤ ∧ Summable terms then (∑' k, terms k) / Z.toReal else 0
end Multipliers
def radiusSquared {N : ℕ} (n center : R3) (X : Ambient N) : ℝ :=
  ∑ j : Fin N, ‖cross3 n (position X j - center)‖ ^ 2
def radiusObservable (N : ℕ) (U : Set R3) (a : ℝ) (n center : R3) : Ambient N → ℝ := by
  classical
  exact (containerAllowed N U a).indicator (radiusSquared n center)
def classicalInertia (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) : ℝ :=
  (1 / 2 : ℝ) * gibbsExpectation (ambientLaw N) (containerFormDomain N U a)
    kinetic kineticPair T (radiusObservable N U a n center)
def physicalRotatingFreeEnergy (N : ℕ) (Ω : Set R3) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) (ω : ℝ) : ℝ :=
  rotatingFreeEnergy N (dilate L Ω) a T n (L.val • x₀) ω
def physicalInertia (N : ℕ) (Ω : Set R3) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) : ℝ :=
  inertia N (dilate L Ω) a T n (L.val • x₀)
def physicalClassicalInertia (N : ℕ) (Ω : Set R3) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) : ℝ :=
  classicalInertia N (dilate L Ω) a T n (L.val • x₀)
def ncriFraction (N : ℕ) (Ω : Set R3) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) : ℝ := by
  classical
  let Icl := physicalClassicalInertia N Ω L a T n x₀
  exact if 0 < Icl then 1 - physicalInertia N Ω L a T n x₀ / Icl else 0
end Operators

end SFLean.Full.Challenge.V2.Stiffness
