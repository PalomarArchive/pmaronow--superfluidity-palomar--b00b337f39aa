module

public import SFLean.Full.Defs.Paths.Gaussian
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Literal slab tests on continuous real lifts. Time is rescaled to [0,1].
The periodic and Euclidean cases share the same real path carrier.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

inductive Geometry where
  | torus (L : Length)
  | container (U : Set R3)

abbrev Site := Fin 3 → ℤ
abbrev Path (N : ℕ) := ContainerPath N
abbrev SinglePath := C(Time, R3)

def center (v : Site) : R3 := WithLp.toLp 2 (fun c => (v c : ℝ))
def distance (g : Geometry) (x y : R3) : ℝ :=
  match g with
  | .torus L => torusDistance L (project L x) (project L y)
  | .container _ => ‖x-y‖
def positionLaw (g : Geometry) (N : ℕ) : Measure (Start N) :=
  match g with
  | .torus L => startLaw N L
  | .container _ => configurationLebesgue N
def canonical (g : Geometry) (x : R3) : R3 :=
  match g with
  | .torus L => WithLp.toLp 2 (fun c =>
      (QuotientAddGroup.equivIcoMod L.property 0 ((x c : ℝ) : AddCircle L.val)).val)
  | .container _ => x
def configurationAt (g : Geometry) {N : ℕ} (x : Path N) (u : Time) : Start N :=
  fun i => canonical g (x u i)
def physicalRegion (g : Geometry) : Set R3 :=
  match g with
  | .torus _ => univ
  | .container U => U
def physicalVolume (g : Geometry) : ℝ :=
  match g with
  | .torus L => L.val^3
  | .container U => (euclideanLebesgue U).toReal
def heatCorrection (g : Geometry) : ℝ :=
  match g with
  | .torus _ => (physicalVolume g)⁻¹
  | .container _ => 0

structure Spatial where
  alpha0 : ℝ
  ell : ℝ
  theta : ℝ
  b : ℝ
  Creg : ℝ

/-- Numerical ranges; the spatial and free-path supply nodes are separate. -/
def spatialRanges (s : Spatial) : Prop :=
  2 ≤ s.alpha0 ∧ 0 < s.ell ∧ 0 < s.theta ∧ 3*s.theta < s.ell/2 ∧
  0 < s.b ∧ s.b < 1 ∧ 0 < s.Creg

structure Parameters where
  geometry : Geometry
  N : ℕ
  alpha : ℝ
  T : ℝ
  t : ℝ

def density (q : Parameters) : ℝ := q.N / physicalVolume q.geometry
def radius (q : Parameters) : ℝ := q.alpha / density q
def delta (q : Parameters) : ℝ := 2*q.t
def beta (q : Parameters) : ℝ := q.T⁻¹
def closeScale (s : Spatial) (q : Parameters) : ℝ := s.b * density q ^ (-(1/3) : ℝ)
def halfMesh (q : Parameters) : ℕ := ⌈q.t / radius q ^ 2⌉₊
def meshCount (q : Parameters) : ℕ := 2*halfMesh q
def clampTime (u : ℝ) : Time :=
  ⟨min 1 (max 0 u), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
def intervalTime (a b : ℝ) (u : Time) : Time := clampTime ((1-u.val)*a+u.val*b)
def diameterOn (a b : ℝ) (z : SinglePath) : ℝ :=
  ‖(⟨fun u : Time × Time =>
    ‖z (intervalTime a b u.1)-z (intervalTime a b u.2)‖, by
      unfold intervalTime clampTime
      fun_prop⟩ : C(Time × Time, ℝ))‖
def pathDiameter (z : SinglePath) : ℝ := diameterOn 0 1 z
def meshOscillation (q : Parameters) (j : Fin (meshCount q)) (z : SinglePath) : ℝ :=
  diameterOn ((j : ℝ)/meshCount q) (((j : ℝ)+1)/meshCount q) z / radius q

/-- Definition 5.2: both halves, cubic mean, and the two physical-time windows. -/
def regular (s : Spatial) (q : Parameters) (z : SinglePath) : Prop :=
  (∀ j, meshOscillation q j z ≤ density q ^ (1/12 : ℝ)) ∧
  ((meshCount q : ℝ)⁻¹ * ∑ j, (1+meshOscillation q j z)^3 ≤ s.Creg) ∧
  diameterOn 0 ((density q)⁻¹/delta q) z ≤ closeScale s q/8 ∧
  diameterOn (1-(density q)⁻¹/delta q) 1 z ≤ closeScale s q/8

def inCell (g : Geometry) (v : Site) (x : R3) : Prop :=
  match g with
  | .torus L =>
    ∀ c, (QuotientAddGroup.equivIcoMod L.property (-L.val/2)
      ((x c - (v c : ℝ) : ℝ) : AddCircle L.val)).val ∈ Ico (-1/2 : ℝ) (1/2)
  | .container _ => ∀ c, x c-(v c : ℝ) ∈ Ico (-1/2 : ℝ) (1/2)
def count (g : Geometry) {N : ℕ} (v : Site) (X : Start N) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => inCell g v (X i)).card
def closeCount (s : Spatial) (q : Parameters) (v : Site) (X : Start q.N) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => distance q.geometry (X i) (center v) ≤ 5 ∧
    ∃ j, j ≠ i ∧ distance q.geometry (X i) (X j) ≤ closeScale s q).card
def visits (g : Geometry) (v : Site) (z : SinglePath) : Prop :=
  ∃ u : Time, distance g (z u) (center v) ≤ 12
def particle {N : ℕ} (x : Path N) (i : Fin N) : SinglePath :=
  ⟨fun u => x u i, by fun_prop⟩
def visitorCount (g : Geometry) {N : ℕ} (v : Site) (x : Path N) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => visits g v (particle x i)).card
def longCount (g : Geometry) {N : ℕ} (v : Site) (x : Path N) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => visits g v (particle x i) ∧
    1 < pathDiameter (particle x i)).card

/-- The six source failures, with the closed radius-12 hitting convention. -/
def bad (s : Spatial) (q : Parameters) (H : ℝ) (j : Fin 6) (v : Site)
    (x : Path q.N) : Prop :=
  ![(count q.geometry v (x zeroTime) : ℝ) < s.ell*density q,
    s.theta*density q ≤ closeCount s q v (x zeroTime),
    s.theta*density q ≤ closeCount s q v (x oneTime),
    H*density q < visitorCount q.geometry v x,
    ¬(∀ i, visits q.geometry v (particle x i) → regular s q (particle x i)),
    s.theta*density q ≤ longCount q.geometry v x] j

def certificate (s : Spatial) (q : Parameters) (H : ℝ) (v : Site)
    (x : Path q.N) : Prop :=
  s.ell*density q ≤ count q.geometry v (x zeroTime) ∧
  (closeCount s q v (x zeroTime) : ℝ) < s.theta*density q ∧
  (closeCount s q v (x oneTime) : ℝ) < s.theta*density q ∧
  (visitorCount q.geometry v x : ℝ) ≤ H*density q ∧
  (∀ i, visits q.geometry v (particle x i) → regular s q (particle x i)) ∧
  (longCount q.geometry v x : ℝ) < s.theta*density q

def siteAllowed (g : Geometry) (depth : ℝ) (v : Site) : Prop :=
  match g with
  | .torus L => ∀ c, 0 ≤ v c ∧ (v c : ℝ) < L.val
  | .container U => center v ∈ U ∧ depth ≤ Metric.infDist (center v) Uᶜ
def allowedSet (g : Geometry) (depth : ℝ) (A : Finset Site) : Prop :=
  ∀ v ∈ A, siteAllowed g depth v
def latticeSet (g : Geometry) (A : Finset Site) : Prop :=
  match g with
  | .torus L => ∀ v ∈ A, ∀ c, 0 ≤ v c ∧ (v c : ℝ) < L.val
  | .container _ => True
def geometricRanges (g : Geometry) : Prop :=
  match g with
  | .torus L => ∃ K : ℕ, 100 ≤ K ∧ L.val = K
  | .container U => IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty
def basicRanges (q : Parameters) : Prop :=
  geometricRanges q.geometry ∧ 0 < q.N ∧ 0 < physicalVolume q.geometry ∧
  2 < density q ∧ 0 < q.alpha ∧ 0 < q.T ∧ 0 < q.t ∧ q.t ≤ 1 ∧ delta q < beta q
def scaleRanges (s : Spatial) (q : Parameters) : Prop :=
  (density q)⁻¹ < q.t ∧ 0 < halfMesh q ∧
  radius q ^ 2/2 ≤ q.t/halfMesh q ∧ q.t/halfMesh q ≤ radius q ^ 2 ∧
  radius q < closeScale s q ∧ closeScale s q < 1/2
def alphaWindow (s : Spatial) (q : Parameters) : Prop :=
  q.alpha ∈ Icc (s.alpha0/2) (2*s.alpha0)
def temperatureWindow (s : Spatial) (q : Parameters) : Prop :=
  q.T ≤ (s.alpha0/16)/Real.log (density q)

end SFLean.Full.Thermal.Slab
