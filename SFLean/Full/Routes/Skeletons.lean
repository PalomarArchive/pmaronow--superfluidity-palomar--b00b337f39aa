module

public import SFLean.Full.Routes.Core
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Routes

abbrev Noise := (Fin 2 × ℕ × ℕ) → unitInterval

def noiseLaw : Measure Noise :=
  Measure.infinitePi (fun _ : Fin 2 × ℕ × ℕ => (volume : Measure unitInterval))

def decay : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 4)
def cvel : ℝ := (1 - decay) / 2
def cdensity : ℝ := (4 : ℝ) ^ ((3 : ℝ) / 4) / (2 * cvel)

def uniform (ω : Noise) (j : Fin 2) (l k : ℕ) : ℝ := 2 * (ω (j,l,k) : ℝ) - 1

def velocity (ω : Noise) (j : Fin 2) (i : ℕ) : ℝ :=
  cvel * ∑' l : ℕ, decay^l * uniform ω j l (i / 2^l)

def position (ω : Noise) (j : Fin 2) (s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range s, velocity ω j i

def revealed (u : ℕ) : MeasurableSpace Noise :=
  ⨆ (q : Fin 2 × ℕ × ℕ) (_ : q.2.2 * 2^q.2.1 < u),
    MeasurableSpace.comap (fun ω : Noise => ω q) inferInstance

def uniformFinite {A : Type*} [MeasurableSpace A] [Fintype A] : Measure A :=
  (Fintype.card A : ℝ≥0∞)⁻¹ • Measure.count

abbrev WindingSeed (K : ℕ) := (Fin K × Fin K) × Noise
abbrev AreaSeed (H : ℕ) := (Fin 3 → Fin (H/2 - (H+2)/3 + 1)) × (Fin 4 → Noise)

def windingLaw (K : ℕ) : Measure (WindingSeed K) := uniformFinite.prod noiseLaw

def areaLaw (H : ℕ) : Measure (AreaSeed H) :=
  uniformFinite.prod (Measure.pi fun _ : Fin 4 => noiseLaw)

def translate (x y : Vertex) : Vertex := ofInt fun i => intCoord x i + intCoord y i

def windingBase (K : ℕ) (ω : WindingSeed K) (s : ℕ) : Vertex :=
  ofInt ![ (s : ℤ), (ω.1.1.val : ℤ) + ⌊position ω.2 0 (min s (K-s))⌋,
       (ω.1.2.val : ℤ) + ⌊position ω.2 1 (min s (K-s))⌋ ]

def rootWidth (H : ℕ) : ℕ := H/2 - (H+2)/3 + 1

def areaRoot (H : ℕ) (x : Vertex) (ω : AreaSeed H) : Vertex :=
  ofInt fun i => intCoord x i + ((H+2)/3 : ℕ) + (ω.1 i).val

def perturb (n : ℕ) (ω : Noise) (j : Fin 2) (s : ℕ) : ℤ :=
  ⌊position ω j (min s (n-s)) / 8⌋

def areaBase (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (s : ℕ) : Vertex :=
  let n : ℤ := (H/64 : ℕ)
  let t : ℤ := s
  let d := perturb (H/64) (ω.2 b) 0 s
  let e := perturb (H/64) (ω.2 b) 1 s
  ofInt (if b = 0 then ![t, -2*t+d, e] else
    if b = 1 then ![n+t, -2*n+2*t+d, e] else
    if b = 2 then ![2*n-t, 2*t+d, e] else ![n-t, 2*n-2*t+d, e])

def axisTail (x : Vertex) (i : Fin 3) (d : ℤ) : List Vertex :=
  (List.range d.natAbs).map fun k =>
    ofInt fun j => intCoord x j + if j = i then Int.sign d * ((k : ℤ)+1) else 0

/-- Refined open arc, including its initial and terminal vertices. -/
def refine (x y : Vertex) : List Vertex :=
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  [x] ++ axisTail x 0 (intCoord y 0-intCoord x 0) ++
    axisTail a 1 (intCoord y 1-intCoord x 1) ++
    axisTail b 2 (intCoord y 2-intCoord x 2)

def segment (n : ℕ) (b : ℕ → Vertex) : List Vertex :=
  (List.range n).flatMap (fun s => (refine (b s) (b (s+1))).dropLast) ++ [b n]

def windingLift (K : ℕ) (ω : WindingSeed K) : List Vertex := segment K (windingBase K ω)

def winding (K : ℕ) (ω : WindingSeed K) : List (Cell K) :=
  ((windingLift K ω).dropLast).map (project K)

def areaSegment (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) : List Vertex :=
  (segment (H/64) (areaBase H ω b)).map (translate (areaRoot H x ω))

def polygon (H : ℕ) (x : Vertex) (ω : AreaSeed H) : List Vertex :=
  (List.finRange 4).flatMap fun b => (areaSegment H x ω b).dropLast

def anchor (H : ℕ) (x : Vertex) (ω : AreaSeed H) (b : Fin 4) : Vertex :=
  translate (areaRoot H x ω) (areaBase H ω b 0)

def cube (H : ℕ) (x : Vertex) : Set Vertex :=
  {y | ∀ i, intCoord x i ≤ intCoord y i ∧ intCoord y i < intCoord x i + H}

def cubeCells (H : ℕ) (x : Vertex) : Finset Vertex :=
  (Finset.univ : Finset (Fin 3 → Fin H)).image fun t =>
    ofInt fun i => intCoord x i + (t i).val

def allTorus (K : ℕ) [NeZero K] : Finset (Cell K) :=
  (Finset.univ : Finset (Fin 3 → ZMod K)).image Cell.mk

def windingGeometry (K : ℕ) (ω : WindingSeed K) : Prop :=
  closed (winding K ω) ∧ K ≤ (winding K ω).length ∧ (winding K ω).length ≤ 3*K ∧
  (∀ i : Fin 3, homology (winding K ω) i = if i = 0 then 1 else 0) ∧
  (∀ t : ZMod K, ((winding K ω).filter fun z => z.coord 0 = t).length ≤ 3) ∧
  (∀ z ∈ windingLift K ω, ∃ t ≤ K, intCoord z 0 = t ∧ dist z (windingBase K ω t) ≤ 1)

def areaGeometry (H : ℕ) (x : Vertex) (ω : AreaSeed H) : Prop :=
  closed (polygon H x ω) ∧ (polygon H x ω).Nodup ∧
  (polygon H x ω).length ≤ 20*(H/64) ∧
  (∀ b : Fin 4, anchor H x ω b ∈ polygon H x ω) ∧
  [anchor H x ω 0, anchor H x ω 1, anchor H x ω 2, anchor H x ω 3].Sublist
    (polygon H x ω) ∧
  (∀ t : ℤ, ((polygon H x ω).filter fun z => intCoord z 0 = t).length ≤ 10) ∧
  (∀ b : Fin 4, ∀ s < H/64, ∀ z ∈ (refine (areaBase H ω b s)
    (areaBase H ω b (s+1))).drop 1, dist z (areaBase H ω b (s+1)) ≤ 3) ∧
  (63:ℝ)/16 * (H/64:ℕ)^2 - 4*(H/64:ℕ) ≤ area (polygon H x ω) ∧
  (∀ z ∈ polygon H x ω, ∀ y, y ∉ cube H x → (H:ℝ)/4 ≤ dist z y)

end SFLean.Full.Routes
