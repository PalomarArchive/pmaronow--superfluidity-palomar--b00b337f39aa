module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section

/-! Path spaces and strict configuration domains, Chapter 1 and §3.1.
Time is rescaled to [0,1]; physical time is β times rescaled time.
-/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace SFLean.Full.Defs.Paths

abbrev Time := unitInterval
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev Length := {L : ℝ // 0 < L}
abbrev Duration := {β : ℝ // 0 < β}
abbrev Torus (L : Length) := Fin 3 → AddCircle L.val
abbrev Configuration (N : ℕ) (L : Length) := Fin N → Torus L
abbrev Start (N : ℕ) := Fin N → R3
abbrev Sector (N : ℕ) := Fin N → Fin 3 → ℤ
abbrev Direction (N : ℕ) := Fin N × Fin 3
abbrev PermCode (N : ℕ) := {σ : Fin N → Fin N // Function.Bijective σ}
abbrev ConfigurationPath (N : ℕ) (L : Length) := C(Time, Configuration N L)
abbrev ContainerPath (N : ℕ) := C(Time, Start N)
abbrev Sample (N : ℕ) (L : Length) := PermCode N × ConfigurationPath N L
abbrev ContainerSample (N : ℕ) := PermCode N × ContainerPath N

def zeroTime : Time := ⟨0, le_rfl, zero_le_one⟩
def oneTime : Time := ⟨1, zero_le_one, le_rfl⟩

/-- Euclidean periodic distance; the product metric alone is insufficient. -/
def torusDistance (L : Length) (x y : Torus L) : ℝ :=
  Real.sqrt (∑ c : Fin 3, dist (x c) (y c) ^ 2)

/-- Strict hard-core configuration set, Chapter 1, P:510. -/
def allowed (N : ℕ) (L : Length) (a : ℝ) : Set (Configuration N L) :=
  {X | ∀ i j : Fin N, i ≠ j → a < torusDistance L (X i) (X j)}

def dilatedContainer (Ω : Set R3) (L : Length) : Set R3 :=
  (fun x : R3 => L.val • x) '' Ω

/-- Arbitrary-container configuration set; no boundary regularity is imposed. -/
def containerAllowed (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) : Set (Start N) :=
  {X | (∀ i, X i ∈ dilatedContainer Ω L) ∧
    ∀ i j : Fin N, i ≠ j → a < ‖X i - X j‖}

def project (L : Length) (x : R3) : Torus L := fun c => (x c : AddCircle L.val)
def projectConfiguration (N : ℕ) (L : Length) (X : Start N) : Configuration N L :=
  fun i => project L (X i)
def integerVector (k : Fin 3 → ℤ) : R3 := WithLp.toLp 2 (fun c => (k c : ℝ))
def translate (N : ℕ) (L : Length) (v : R3) (X : Configuration N L) : Configuration N L :=
  fun i c => X i c + (v c : AddCircle L.val)

def euclideanLebesgue : Measure R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.addHaar
def configurationLebesgue (N : ℕ) : Measure (Start N) :=
  Measure.pi (fun _ => euclideanLebesgue)
def fundamentalCube (N : ℕ) (L : Length) : Set (Start N) :=
  {X | ∀ i c, X i c ∈ Ico 0 L.val}
def startLaw (N : ℕ) (L : Length) : Measure (Start N) :=
  (configurationLebesgue N).restrict (fundamentalCube N L)
def torusLebesgue (N : ℕ) (L : Length) : Measure (Configuration N L) :=
  (startLaw N L).map (projectConfiguration N L)

/-- Survival at every time, including both endpoints. -/
def survives (N : ℕ) (L : Length) (a : ℝ) : Set (ConfigurationPath N L) :=
  {x | ∀ t : Time, x t ∈ allowed N L a}
def containerSurvives (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) : Set (ContainerPath N) :=
  {x | ∀ t : Time, x t ∈ containerAllowed N L a Ω}
def closedEndpoints (N : ℕ) (L : Length) (s : Sample N L) : Prop :=
  ∀ i, s.2 oneTime i = s.2 zeroTime (s.1.val i)
def containerClosedEndpoints (N : ℕ) (s : ContainerSample N) : Prop :=
  ∀ i, s.2 oneTime i = s.2 zeroTime (s.1.val i)

end SFLean.Full.Defs.Paths
