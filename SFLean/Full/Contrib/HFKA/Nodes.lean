module

public import SFLean.Full.Contrib.HFKA.Geometry

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.HFKA

open BHYP

/-- Geometry of a fixed exhaustion, including open sets of infinite measure. -/
def EuclideanInnerGeometryStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)), IsOpen G →
    (∀ n, IsOpen (innerDomain G n) ∧ Bornology.IsBounded (innerDomain G n) ∧
      IsCompact (closure (innerDomain G n)) ∧ closure (innerDomain G n) ⊆ G) ∧
    Monotone (innerDomain G) ∧
    ∀ K : Set (Euclidean ι), IsCompact K → K ⊆ G →
      ∀ᶠ n in atTop, K ⊆ innerDomain G n

/-- No symmetry or boundary condition is part of this whole-space estimate. -/
def FreeGaussianGraphStatement (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (g : EuclideanL2 ι) (C : ℝ), 0 ≤ C →
    (∀ n, freeIncrementEnergy ι (bufferTime n) g ≤ ENNReal.ofReal (2*C*bufferTime n)) →
    ∃ u ∈ euclideanFormDomain ι Set.univ,
      Operators.scalar u = g ∧ ‖u‖^2 ≤ ‖g‖^2 + C

def EuclideanFreeGaussianGraphStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], FreeGaussianGraphStatement ι

/-- The labelled version of the buffered-resolvent construction. -/
def BoundedZeroFromFreeGraphStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)),
    IsOpen G → Bornology.IsBounded G → FreeGaussianGraphStatement ι →
      euclideanZeroEnergy ι (fun _ => 1) G

/-- A useful milestone independent of the later transports and potentials. -/
def EuclideanBoundedZeroStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)),
    IsOpen G → Bornology.IsBounded G → euclideanZeroEnergy ι (fun _ => 1) G

/-- Strong inner-resolvent convergence and compact-core form convergence.
The approximating domains are fixed above; no finite-measure premise on G occurs. -/
def EuclideanExhaustionStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)), IsOpen G →
    (∀ n, euclideanZeroEnergy ι (fun _ => 1) (innerDomain G n)) →
      euclideanZeroEnergy ι (fun _ => 1) G

/-- The source open set is the inverse image under x_i = sqrt(kappa_i) y_i. -/
def EuclideanDiagonalTransportStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ), (∀ i, 0 < κ i) →
    ∀ G : Set (Euclidean ι), IsOpen G →
      euclideanZeroEnergy ι (fun _ => 1) (scaledDomain κ G) →
        euclideanZeroEnergy ι κ G

/-- Bounded scalar perturbation with the literal weighted bridge kernel. -/
def EuclideanPotentialPerturbationStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ), (∀ i, 0 < κ i) →
    ∀ G : Set (Euclidean ι), IsOpen G → euclideanZeroEnergy ι κ G →
    ∀ V : Euclidean ι → ℝ, Measurable V → ∀ M : ℝ, 0 ≤ M → (∀ x, |V x| ≤ M) →
      KernelEnergyStatement (euclideanLaw ι) (euclideanFormDomain ι G)
        (scalarForm (euclideanLaw ι) κ V) (euclideanKernel ι κ G V) M

/-- This can be proved by generalizing the vendor's periodic free-energy argument. -/
def PeriodicZeroStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ),
    (∀ i, 0 < κ i) → ∀ G : Set (Periodic ι L), IsOpen G → periodicZeroEnergy ι L κ G

/-- Alternative to an independent periodic proof. Periodic functions on the cover
need localization before any Euclidean L2 argument. -/
def PeriodicLiftTransportStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ),
    (∀ i, 0 < κ i) → ∀ G : Set (Periodic ι L), IsOpen G →
      euclideanZeroEnergy ι κ (periodicCover ι L G) → periodicZeroEnergy ι L κ G

def PeriodicPotentialPerturbationStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ),
    (∀ i, 0 < κ i) → ∀ G : Set (Periodic ι L), IsOpen G →
    periodicZeroEnergy ι L κ G → ∀ V : Periodic ι L → ℝ, Measurable V →
    ∀ M : ℝ, 0 ≤ M → (∀ x, |V x| ≤ M) →
      KernelEnergyStatement (periodicLaw ι L) (periodicFormDomain ι L G)
        (scalarForm (periodicLaw ι L) κ V) (periodicKernel ι L κ G V) M

/-- A finite-group restriction and concrete law/core/kernel dictionary, at V=0. -/
def ContainerSymmetryTransportStatement : Prop :=
  ∀ N, 0 < N → ∀ U a, IsOpen U → Bornology.IsBounded U → 0 < a →
    (Operators.containerAllowed N U a).Nonempty →
    euclideanZeroEnergy (Operators.Direction N) (fun _ => 1)
      (Operators.containerAllowed N U a) →
      KernelEnergyStatement (Operators.ambientLaw N) (Operators.containerFormDomain N U a)
        Operators.kinetic (fun t => Fix2.OP.containerKernel N U a t.val) 0

def FreeLatticeFinitenessStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ),
    (∀ i, 0 < κ i) → ∀ t x y, freeLatticeMass ι L κ t x y ≠ ⊤

def PeriodicMassFinitenessStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length) (κ : ι → ℝ),
    (∀ i, 0 < κ i) → ∀ (G : Set (Periodic ι L)), IsOpen G →
    ∀ (V : Periodic ι L → ℝ), Measurable V → ∀ M : ℝ, 0 ≤ M →
    (∀ x, |V x| ≤ M) → ∀ t x y, periodicMass ι L κ G V t x y ≠ ⊤

end SFLean.Full.Contrib.HFKA
