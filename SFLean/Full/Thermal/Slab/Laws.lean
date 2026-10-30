module

public import SFLean.Full.Thermal.Slab.Vocabulary
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-! Ordinary and purified slab laws from explicit unnormalized Brownian bridges.
Periodic paths are represented by their real lifts starting in a fundamental cell.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

/-- Positive-duration extension outside the physical parameter range. -/
def duration (u : ℝ) : Duration :=
  ⟨if 0 < u then u else 1, by split <;> positivity⟩
def freeBridge (g : Geometry) (N : ℕ) (u : ℝ) (X Y : Start N) : Measure (Path N) :=
  match g with
  | .torus L => Measure.sum (fun k : Sector N =>
      euclideanBridge N (duration u) X (liftedEndpoint N L Y k))
  | .container _ => euclideanBridge N (duration u) X Y
def allowed (g : Geometry) (N : ℕ) (r : ℝ) : Set (Start N) :=
  {X | (∀ i, X i ∈ physicalRegion g) ∧
    ∀ i j, i ≠ j → r < distance g (X i) (X j)}
def survival (g : Geometry) (N : ℕ) (r : ℝ) : Set (Path N) :=
  {x | ∀ u : Time, x u ∈ allowed g N r}
def labelledKernel (g : Geometry) (N : ℕ) (r u : ℝ) (X Y : Start N) : ℝ≥0∞ :=
  freeBridge g N u X Y (survival g N r)
def symmetricKernel (g : Geometry) (N : ℕ) (r u : ℝ) (X Y : Start N) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∑ pi : Equiv.Perm (Fin N),
    labelledKernel g N r u X (fun i => Y (pi i))
def partitionAt (g : Geometry) (N : ℕ) (r u : ℝ) : ℝ≥0∞ :=
  ∫⁻ X, symmetricKernel g N r u X X ∂positionLaw g N
def partition (q : Parameters) : ℝ≥0∞ :=
  partitionAt q.geometry q.N (radius q) (beta q)
def equilibrium (q : Parameters) : Measure (Start q.N) :=
  (positionLaw q.geometry q.N).withDensity fun X =>
    (partition q)⁻¹ * symmetricKernel q.geometry q.N (radius q) (beta q) X X
def freeMotion (g : Geometry) (N : ℕ) (u : ℝ) : Measure (Path N) :=
  (positionLaw g N).bind fun X =>
    (positionLaw g N).bind fun Y => freeBridge g N u X Y
def purified (q : Parameters) : Measure (Path q.N × Start q.N) :=
  ((freeMotion q.geometry q.N (delta q)).prod (positionLaw q.geometry q.N)).withDensity
    fun z => (partition q)⁻¹ *
      symmetricKernel q.geometry q.N (radius q) (beta q/2-q.t) z.2 (z.1 zeroTime) *
      symmetricKernel q.geometry q.N (radius q) (beta q/2-q.t) (z.1 oneTime) z.2 *
      (survival q.geometry q.N (radius q)).indicator (fun _ => 1) z.1
def purifiedPaths (q : Parameters) : Measure (Path q.N) := (purified q).map Prod.fst
def commonPaths (q : Parameters) : Measure (Path q.N) :=
  (freeMotion q.geometry q.N (delta q)).withDensity fun x =>
    (partition q)⁻¹ * symmetricKernel q.geometry q.N (radius q) (beta q-delta q)
      (x oneTime) (x zeroTime) *
      (survival q.geometry q.N (radius q)).indicator (fun _ => 1) x

abbrev SlabSample (N : ℕ) := Start N × (Start N × (PermCode N × Path N))
def oneSlab (q : Parameters) : Measure (SlabSample q.N) :=
  ((q.N.factorial : ℝ≥0∞) * partition q)⁻¹ •
    Measure.sum (fun pi : Equiv.Perm (Fin q.N) =>
      (positionLaw q.geometry q.N).bind fun Y =>
      (positionLaw q.geometry q.N).bind fun Z =>
        symmetricKernel q.geometry q.N (radius q) (beta q-delta q) Z Y •
          (((freeBridge q.geometry q.N (delta q) Y (fun i => Z (pi i))).restrict
            (survival q.geometry q.N (radius q))).map fun x => (Y, Z, ⟨pi, pi.bijective⟩, x)))
def oneSlabPaths (q : Parameters) : Measure (Path q.N) :=
  (oneSlab q).map fun z => z.2.2.2

def jointBound (s : Spatial) (q : Parameters) (H p : ℝ) (depth : ℝ)
    (mu : Measure (Path q.N)) : Prop :=
  ∀ A : Finset Site, allowedSet q.geometry depth A →
    mu {x | ∀ v ∈ A, ¬certificate s q H v x} ≤ ENNReal.ofReal (p^A.card)
def singleTestBound (s : Spatial) (q : Parameters) (H p : ℝ) (depth : ℝ)
    (mu : Measure (Path q.N)) (j : Fin 6) : Prop :=
  ∀ A : Finset Site, allowedSet q.geometry depth A →
    mu {x | ∀ v ∈ A, bad s q H j v x} ≤ ENNReal.ofReal (p^A.card)

end SFLean.Full.Thermal.Slab
