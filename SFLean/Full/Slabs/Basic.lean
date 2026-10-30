module

public import SFLean.Full.Defs.Paths.Challenge
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

/-! Concrete bridge factors and the finite imaginary-time partition, P:1566–1606.
All path intervals are rescaled to [0,1]. The two model constructors below
use the frozen generator-Δ bridges and Bose laws without changing them.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths

abbrev Config (N : ℕ) (X : Type) := Fin N → X
abbrev SlabPath (N : ℕ) (X : Type) [TopologicalSpace X] := C(Time, Config N X)
abbrev Slab (N : ℕ) (X : Type) [TopologicalSpace X] := PermCode N × SlabPath N X

/-- Data only; the physical constructors fix every field by a formula. -/
structure Gas (N : ℕ) (X : Type) [TopologicalSpace X] [MeasurableSpace X] where
  spatial : Measure (Config N X)
  configurations : Set (Config N X)
  bridge : Duration → Config N X → Config N X → Measure (SlabPath N X)
  survival : Set (SlabPath N X)
  Z : Duration → ℝ≥0∞
  law : Duration → Measure (Slab N X)
  piece : Slab N X → R3
  point : X

def torusGas (N : ℕ) (L : Length) (a : ℝ) : Gas N (Torus L) where
  spatial := torusLebesgue N L
  configurations := allowed N L a
  bridge := fun s Y Z => torusBridge N L s (representative N L Y) (representative N L Z)
  survival := survives N L a
  Z := partition N L a
  law := bose N L a
  piece := winding N L
  point := 0

def containerGas (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (x₀ : R3) : Gas N R3 where
  spatial := configurationLebesgue N
  configurations := containerAllowed N L a Ω
  bridge := euclideanBridge N
  survival := containerSurvives N L a Ω
  Z := containerPartition N L a Ω
  law := containerBose N L a Ω
  piece := area N x₀
  point := 0

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def cutMeasure (G : Gas N X) : Measure (Config N X) := G.spatial.restrict G.configurations
def codeEquiv (π : PermCode N) : Equiv.Perm (Fin N) := Equiv.ofBijective π.val π.property
def identityCode (N : ℕ) : PermCode N := ⟨id, Function.bijective_id⟩
def defaultSlab (G : Gas N X) : Slab N X :=
  (identityCode N, ContinuousMap.const Time (fun _ => G.point))

/-- The literal permutation average, including killing at every time. -/
def rawSlab (G : Gas N X) (s : Duration) (c : Config N X × Config N X) :
    Measure (Slab N X) :=
  (N.factorial : ℝ≥0∞)⁻¹ • Measure.sum (fun π : Equiv.Perm (Fin N) =>
    ((G.bridge s c.1 (fun i => c.2 (π i))).restrict G.survival).map
      (fun x => (⟨π, π.bijective⟩, x)))

def kernelMass (G : Gas N X) (s : Duration) (c : Config N X × Config N X) : ℝ≥0∞ :=
  rawSlab G s c univ

/-- A single fixed Dirac fallback is used on zero and infinite fibers.
Finiteness nodes exclude the latter for the physical models. -/
def slabLaw (G : Gas N X) (s : Duration) (c : Config N X × Config N X) :
    Measure (Slab N X) :=
  if kernelMass G s c = 0 ∨ kernelMass G s c = ⊤ then Measure.dirac (defaultSlab G)
  else (kernelMass G s c)⁻¹ • rawSlab G s c

def SlabKernelMeasurable (G : Gas N X) : Prop := ∀ s : Duration, Measurable (slabLaw G s)

def conditionalKernel (G : Gas N X) (hm : SlabKernelMeasurable G) (s : Duration) :
    ProbabilityTheory.Kernel (Config N X × Config N X) (Slab N X) :=
  ⟨slabLaw G s, hm s⟩

def fullCount (β δ : Duration) : ℕ := ⌊β.val / δ.val⌋₊
def remainder (β δ : Duration) : ℝ := β.val - (fullCount β δ : ℝ) * δ.val
def slabCount (β δ : Duration) : ℕ := fullCount β δ + if 0 < remainder β δ then 1 else 0
def slabDuration (β δ : Duration) (j : Fin (slabCount β δ)) : Duration :=
  if j.val < fullCount β δ then δ else
    if hr : 0 < remainder β δ then ⟨remainder β δ, hr⟩ else δ
def complementDuration (β δ : Duration) : Duration :=
  if h : δ.val < β.val then ⟨β.val - δ.val, sub_pos.mpr h⟩ else δ
def fullIndex (β δ : Duration) (j : Fin (fullCount β δ)) : Fin (slabCount β δ) :=
  ⟨j.val, j.isLt.trans_le (Nat.le_add_right _ _)⟩
def nextIndex {J : ℕ} (j : Fin J) : Fin J :=
  ⟨(j.val + 1) % J, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

abbrev Cuts (N : ℕ) (X : Type) (β δ : Duration) := Fin (slabCount β δ) → Config N X
abbrev Pieces (N : ℕ) (X : Type) [TopologicalSpace X] (β δ : Duration) :=
  Fin (slabCount β δ) → Slab N X
abbrev Decomposed (N : ℕ) (X : Type) [TopologicalSpace X] (β δ : Duration) :=
  Cuts N X β δ × Pieces N X β δ

def adjacentCuts (β δ : Duration) (j : Fin (slabCount β δ)) (c : Cuts N X β δ) :
    Config N X × Config N X := (c j, c (nextIndex j))
def fullCuts (β δ : Duration) (j : Fin (fullCount β δ)) (c : Cuts N X β δ) :
    Config N X × Config N X := adjacentCuts β δ (fullIndex β δ j) c
def fullPiece (β δ : Duration) (j : Fin (fullCount β δ)) (w : Decomposed N X β δ) : Slab N X :=
  w.2 (fullIndex β δ j)

def cutBase (G : Gas N X) (β δ : Duration) : Measure (Cuts N X β δ) :=
  Measure.pi (fun _ => cutMeasure G)
def rawProduct (G : Gas N X) (β δ : Duration) (c : Cuts N X β δ) :
    Measure (Pieces N X β δ) :=
  Measure.pi (fun j => rawSlab G (slabDuration β δ j) (adjacentCuts β δ j c))

/-- Equation (3.36): Z is the full Bose normalizer, not the mass of this construction. -/
def decomposedLaw (G : Gas N X) (β δ : Duration) : Measure (Decomposed N X β δ) :=
  (G.Z β)⁻¹ • (cutBase G β δ).bind (fun c =>
    (rawProduct G β δ c).map (fun p => (c, p)))
def cutDensity (G : Gas N X) (β δ : Duration) (c : Cuts N X β δ) : ℝ≥0∞ :=
  (G.Z β)⁻¹ * ∏ j, kernelMass G (slabDuration β δ j) (adjacentCuts β δ j c)
def cutLaw (G : Gas N X) (β δ : Duration) : Measure (Cuts N X β δ) :=
  (cutBase G β δ).withDensity (cutDensity G β δ)
def conditionalProduct (G : Gas N X) (β δ : Duration) (c : Cuts N X β δ) :
    Measure (Pieces N X β δ) :=
  Measure.pi (fun j => slabLaw G (slabDuration β δ j) (adjacentCuts β δ j c))

/-- The complete-slab marginal, P:1598–1602, with complementary time β−δ. -/
def oneSlabLaw (G : Gas N X) (β δ : Duration) :
    Measure ((Config N X × Config N X) × Slab N X) :=
  (G.Z β)⁻¹ • ((cutMeasure G).prod (cutMeasure G)).bind (fun c =>
    kernelMass G (complementDuration β δ) (c.2, c.1) •
      (rawSlab G δ c).map (fun d => (c, d)))

def TorusStanding (N : ℕ) (L : Length) (a : ℝ) : Prop :=
  1 ≤ N ∧ 0 < a ∧ (allowed N L a).Nonempty
def ContainerStanding (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) : Prop :=
  1 ≤ N ∧ 0 < a ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    (containerAllowed N L a Ω).Nonempty

/-- Close a generic formula over exactly the two physical constructors. -/
def Physical (P : ∀ (N : ℕ) (X : Type) [TopologicalSpace X] [MeasurableSpace X], Gas N X → Prop) : Prop :=
  (∀ (N : ℕ) (L : Length) (a : ℝ), TorusStanding N L a → P N (Torus L) (torusGas N L a)) ∧
  (∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (x₀ : R3),
    ContainerStanding N L a Ω → P N R3 (containerGas N L a Ω x₀))

end SFLean.Full.Slabs
