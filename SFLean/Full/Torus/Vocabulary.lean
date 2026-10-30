module

public import SFLean.Full.Defs.Paths.Observables
public import SFLean.Full.Defs.Operators.Spectral
public import SFLean.Statements.Skeleton.Geometry
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Dist
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

/-! Concrete torus slab coordinates, P:3461–3558. Time is normalized to [0,1]. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

structure SlabParams where
  N : ℕ
  K : ℕ+
  α : ℝ
  β : Duration
  t : Duration
  sc : SFLean.Skeleton.Spatial
  m : ℕ
  M : ℕ

def side (p : SlabParams) : Length := ⟨p.K.val, Nat.cast_pos.mpr p.K.property⟩
def slabDuration (p : SlabParams) : Duration := ⟨2*p.t.val, mul_pos (by norm_num) p.t.property⟩
def restDuration (p : SlabParams) : Duration :=
  if h : 0 < p.β.val-2*p.t.val then ⟨p.β.val-2*p.t.val,h⟩ else ⟨1,zero_lt_one⟩
def D (p : SlabParams) : ℝ := p.N / (p.K.val : ℝ)^3
def r (p : SlabParams) : ℝ := p.α / D p
def s0 (p : SlabParams) : ℝ := p.sc.b0 * D p ^ (-(1/3 : ℝ))
def mt (p : SlabParams) : ℕ := ⌈p.t.val / r p ^ 2⌉₊
abbrev Row (p : SlabParams) := Fin p.N
abbrev Cell (p : SlabParams) := Fin 3 → Fin p.K.val
abbrev RowPath (p : SlabParams) := C(Time, Torus (side p))
abbrev Cuts (p : SlabParams) := Configuration p.N (side p) × Configuration p.N (side p)
abbrev SlabSample (p : SlabParams) :=
  Cuts p × (PermCode p.N × ConfigurationPath p.N (side p))
structure LabelList (p : SlabParams) where
  entries : List (Row p)
  deriving DecidableEq
instance labelListMeasurable (p : SlabParams) : MeasurableSpace (LabelList p) := ⊤
instance labelListSingletons (p : SlabParams) : MeasurableSingletonClass (LabelList p) :=
  ⟨fun _ => trivial⟩
abbrev Allocation (p : SlabParams) := Cell p → LabelList p
abbrev Marked (p : SlabParams) := SlabSample p × Allocation p
abbrev Exposed (p : SlabParams) :=
  Cuts p × ((Row p → Bool) × (Allocation p × (Row p → Unit ⊕ (Row p × RowPath p))))

def cellCenter (p : SlabParams) (v : Cell p) : R3 :=
  WithLp.toLp 2 (fun c => (v c).val)
def inCell (p : SlabParams) (v : Cell p) (x : Torus (side p)) : Prop :=
  ∀ c, ∃ u ∈ Ico (-(1/2 : ℝ)) (1/2),
    x c = ((v c).val + u : ℝ)
def cellDist (p : SlabParams) (v w : Cell p) : ℕ :=
  Finset.univ.sup (fun c => min (Nat.dist (v c).val (w c).val)
    (p.K.val-Nat.dist (v c).val (w c).val))
def face (p : SlabParams) (v w : Cell p) : Prop :=
  ∃ c, min (Nat.dist (v c).val (w c).val)
    (p.K.val-Nat.dist (v c).val (w c).val) = 1 ∧ ∀ j, j ≠ c → v j = w j
def targets (p : SlabParams) (v : Cell p) : Finset (Cell p) :=
  Finset.univ.filter (fun w => w = v ∨ face p v w)
def cellBox (p : SlabParams) (v : Cell p) : Set R3 :=
  {u | ∀ c, cellCenter p v c-1/2 ≤ u c ∧ u c < cellCenter p v c+1/2}
def pathOf (p : SlabParams) (s : SlabSample p) (i : Row p) : RowPath p :=
  particlePath p.N (side p) s.2.2 i
def lift (p : SlabParams) (ω : RowPath p) : C(Time,R3) := liftedPath (side p) ω
def diameterOn (p : SlabParams) (ω : RowPath p) (A : Set Time) : ℝ :=
  sSup {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖lift p ω u-lift p ω v‖}
def meshWindow (p : SlabParams) (k : ℕ) : Set Time :=
  {s | (k : ℝ)/(2*mt p) ≤ s.val ∧ s.val ≤ (k+1 : ℕ)/(2*(mt p : ℝ))}
def oscillation (p : SlabParams) (ω : RowPath p) (k : ℕ) : ℝ :=
  diameterOn p ω (meshWindow p k) / r p
def firstWindow (p : SlabParams) : Set Time := {s | s.val ≤ (D p)⁻¹/(2*p.t.val)}
def lastWindow (p : SlabParams) : Set Time := {s | 1-(D p)⁻¹/(2*p.t.val) ≤ s.val}

/-- Definition 9.1 (`def:slab-half`), minus half, P:3489. -/
def halfMinus (p : SlabParams) (y : Torus (side p)) (ω : RowPath p) : Prop :=
  ω zeroTime = y ∧
  (∀ s : Time, s.val ≤ 1/2 → ‖lift p ω s-lift p ω zeroTime‖ ≤ 20) ∧
  (∀ k ∈ Finset.range (mt p), oscillation p ω k ≤ D p ^ (1/12 : ℝ)) ∧
  (∑ k ∈ Finset.range (mt p), (1+oscillation p ω k)^3) / mt p ≤ 2*p.sc.Creg ∧
  diameterOn p ω (firstWindow p) ≤ s0 p/8
/-- Definition 9.1 (`def:slab-half`), plus half, P:3496. -/
def halfPlus (p : SlabParams) (z : Torus (side p)) (ω : RowPath p) : Prop :=
  ω oneTime = z ∧
  (∀ s : Time, 1/2 ≤ s.val → ‖lift p ω s-lift p ω oneTime‖ ≤ 20) ∧
  (∀ k ∈ Finset.Ico (mt p) (2*mt p), oscillation p ω k ≤ D p ^ (1/12 : ℝ)) ∧
  (∑ k ∈ Finset.Ico (mt p) (2*mt p), (1+oscillation p ω k)^3) / mt p ≤ 2*p.sc.Creg ∧
  diameterOn p ω (lastWindow p) ≤ s0 p/8
/-- Definition 8.3 (`def:thermal-regular`), literal full mesh and both windows. -/
def regular (p : SlabParams) (ω : RowPath p) : Prop :=
  (∀ k ∈ Finset.range (2*mt p), oscillation p ω k ≤ D p ^ (1/12 : ℝ)) ∧
  (∑ k ∈ Finset.range (2*mt p), (1+oscillation p ω k)^3)/(2*mt p) ≤ p.sc.Creg ∧
  diameterOn p ω (firstWindow p) ≤ s0 p/8 ∧ diameterOn p ω (lastWindow p) ≤ s0 p/8
/-- Definition 9.2 (`def:slab-eligible`), endpoint separation and separate half tests. -/
def eligible (p : SlabParams) (s : SlabSample p) (i : Row p) : Prop :=
  (∀ k, k ≠ i → s0 p < torusDistance (side p) (s.1.1 i) (s.1.1 k)) ∧
  (∀ l, l ≠ s.2.1.val i → s0 p < torusDistance (side p) (s.1.2 (s.2.1.val i)) (s.1.2 l)) ∧
  halfMinus p (s.1.1 i) (pathOf p s i) ∧ halfPlus p (s.1.2 (s.2.1.val i)) (pathOf p s i)
def eligibleRows (p : SlabParams) (s : SlabSample p) (v : Cell p) : Finset (Row p) :=
  Finset.univ.filter (fun i => inCell p v (s.1.1 i) ∧ eligible p s i)
def listChoices (p : SlabParams) (s : SlabSample p) (v : Cell p) : Finset (LabelList p) :=
  if p.m*p.M ≤ (eligibleRows p s v).card then
    (((eligibleRows p s v).toList.permutations.map
      (fun L => LabelList.mk (List.take (p.m*p.M) L))).toFinset) else {⟨[]⟩}
def listLaw (p : SlabParams) (s : SlabSample p) (v : Cell p) : Measure (LabelList p) :=
  ((listChoices p s v).card : ℝ≥0∞)⁻¹ • ∑ L ∈ listChoices p s v, Measure.dirac L
def allocationLaw (p : SlabParams) (s : SlabSample p) : Measure (Allocation p) :=
  Measure.pi (listLaw p s)

/-- Equation (8.3) (`eq:thermal-one-slab`), ordinary canonical slab, P:3293. -/
def rawSlab (p : SlabParams) : Measure (SlabSample p) :=
  Measure.sum (fun π : Equiv.Perm (Row p) =>
    ((torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p))).bind (fun yz =>
      symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1 •
      (((torusBridge p.N (side p) (slabDuration p)
        (representative p.N (side p) yz.1)
        (representative p.N (side p) (fun i => yz.2 (π i)))).restrict
          (survives p.N (side p) (r p))).map (fun ω => (yz,(⟨π,π.bijective⟩,ω))))))
def ordinarySlab (p : SlabParams) : Measure (SlabSample p) :=
  ((p.N.factorial : ℝ≥0∞) * partition p.N (side p) (r p) p.β)⁻¹ • rawSlab p
def markedSlab (p : SlabParams) : Measure (Marked p) :=
  (ordinarySlab p).bind (fun s => (allocationLaw p s).map (fun L => (s,L)))
def retained (p : SlabParams) (L : Allocation p) : Finset (Row p) :=
  Finset.univ.biUnion (fun v => (L v).entries.toFinset)
def groupRows (p : SlabParams) (L : Allocation p) (a : ℕ) (v : Cell p) : Finset (Row p) :=
  ((((L v).entries).drop ((a-1)*p.M)).take p.M).toFinset
/-- Section 9.3 (`sec:slab-law`): no retained endpoint assignment is exposed. -/
def expose (p : SlabParams) (z : Marked p) : Exposed p :=
  (z.1.1, (fun i => decide (eligible p z.1 i), (z.2, fun i =>
    if i ∈ retained p z.2 then Sum.inl () else Sum.inr (z.1.2.1.val i,pathOf p z.1 i))))
def exposedLaw (p : SlabParams) : Measure (Exposed p) := (markedSlab p).map (expose p)
def rows (p : SlabParams) (E : Exposed p) := retained p E.2.2.1
def slots (p : SlabParams) (E : Exposed p) : Finset (Row p) :=
  Finset.univ.filter (fun j => ∀ i, ∀ ω, E.2.2.2 i ≠ Sum.inr (j,ω))
def anchor (p : SlabParams) (E : Exposed p) (i : Row p) : Cell p :=
  if h : ∃ v, i ∈ (E.2.2.1 v).entries then h.choose else fun _ => ⟨0,p.K.property⟩
def avoidsFrozen (p : SlabParams) (E : Exposed p) (ω : RowPath p) : Prop :=
  ∀ k j η, E.2.2.2 k = Sum.inr (j,η) → ∀ s : Time,
    r p < torusDistance (side p) (ω s) (η s)
def permitted (p : SlabParams) (E : Exposed p) (i j : Row p) : Set (RowPath p) :=
  {ω | halfMinus p (E.1.1 i) ω ∧ halfPlus p (E.1.2 j) ω ∧ avoidsFrozen p E ω}
def singleBridge (p : SlabParams) (E : Exposed p) (i j : Row p) : Measure (RowPath p) :=
  ((torusBridge 1 (side p) (slabDuration p)
    (fun _ => representative p.N (side p) E.1.1 i)
    (fun _ => representative p.N (side p) E.1.2 j))).map
      (fun ω => particlePath 1 (side p) ω 0)
def rowKernel (p : SlabParams) (E : Exposed p) (i j : Row p) : Measure (RowPath p) :=
  (singleBridge p E i j).restrict (permitted p E i j)
def pass (p : SlabParams) (E : Exposed p) (i k : Row p) (ω η : RowPath p) : Prop :=
  cellDist p (anchor p E i) (anchor p E k) ≤ 123 →
    ∀ s : Time, r p < torusDistance (side p) (ω s) (η s)
def slabWinding (p : SlabParams) (z : Marked p) : R3 :=
  (p.K.val : ℝ)⁻¹ • ∑ i, displacement (side p) (pathOf p z.1 i)
def phi (p : SlabParams) (z : Marked p) : ℝ := slabWinding p z 0
def cuts (p : SlabParams) (z : Marked p) : Cuts p := z.1.1

end SFLean.Full.Torus
