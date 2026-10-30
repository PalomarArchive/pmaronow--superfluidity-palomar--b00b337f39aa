module

public import SFLean.Full.NCRI.GainNodes
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Dist

@[expose] public section

/-! Literal Euclidean Chapter 9 coordinates. Only depth-64 cells allocate retained rows.
Frozen rows retain their wall conditions; retained row kernels have no wall factor.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.NCRI.Local

structure Parameters where
  Ω : Set R3
  N : ℕ
  K : LatticeScale
  alpha : ℝ
  temperature : Temperature
  t : Duration
  spatial : Spatial
  groups : ℕ
  perCell : ℕ
def side (p : Parameters) : Length := latticeLength p.K
def D (p : Parameters) : ℝ := density p.Ω p.N (side p)
def r (p : Parameters) : ℝ := p.alpha/D p
def delta (p : Parameters) : Duration := ⟨2*p.t.val, mul_pos (by norm_num) p.t.property⟩
def rest (p : Parameters) : Duration :=
  if h : 0 < p.temperature.val⁻¹-2*p.t.val then ⟨_, h⟩ else ⟨1, zero_lt_one⟩
def active (p : Parameters) : Finset Cell :=
  if h : {v : Cell | interior (dilate (side p) p.Ω) 64 v}.Finite then h.toFinset else ∅
abbrev ActiveCell (p : Parameters) := {v : Cell // v ∈ active p}
abbrev Row (p : Parameters) := Fin p.N
abbrev Cuts (p : Parameters) := (Fin p.N → R3) × (Fin p.N → R3)
abbrev SlabSample (p : Parameters) := Cuts p × (SFLean.Full.Defs.Paths.PermCode p.N × ConfigurationPath p.N)
structure LabelList (p : Parameters) where
  entries : List (Row p)
  deriving DecidableEq
instance labelListMeasurable (p : Parameters) : MeasurableSpace (LabelList p) := ⊤
instance labelListSingletons (p : Parameters) : MeasurableSingletonClass (LabelList p) := ⟨fun _ => trivial⟩
abbrev Allocation (p : Parameters) := ActiveCell p → LabelList p
abbrev Marked (p : Parameters) := SlabSample p × Allocation p
abbrev Exposed (p : Parameters) :=
  Cuts p × ((Row p → Bool) × (Allocation p × (Row p → Unit ⊕ (Row p × Path))))
def pathOf (p : Parameters) (s : SlabSample p) (i : Row p) : Path := particle s.2.2 i
def halfMesh (p : Parameters) : ℕ := ⌈p.t.val/r p^2⌉₊
def window (p : Parameters) (k : ℕ) : Set Time :=
  {s | (k : ℝ)/(2*halfMesh p) ≤ s.val ∧ s.val ≤ (k+1 : ℕ)/(2*(halfMesh p : ℝ))}
def diameterOn (z : Path) (A : Set Time) : ℝ := Metric.diam (z '' A)
def oscillation (p : Parameters) (z : Path) (k : ℕ) : ℝ := diameterOn z (window p k)/r p
def firstWindow (p : Parameters) : Set Time := {s | s.val ≤ (D p)⁻¹/(2*p.t.val)}
def lastWindow (p : Parameters) : Set Time := {s | 1-(D p)⁻¹/(2*p.t.val) ≤ s.val}
def halfMinus (p : Parameters) (y : R3) (z : Path) : Prop :=
  z 0 = y ∧ (∀ s : Time, s.val ≤ 1/2 → ‖z s-z 0‖ ≤ 20) ∧
  (∀ k ∈ Finset.range (halfMesh p), oscillation p z k ≤ D p ^ (1/12 : ℝ)) ∧
  (∑ k ∈ Finset.range (halfMesh p), (1+oscillation p z k)^3)/(halfMesh p : ℝ) ≤ 2*p.spatial.Creg ∧
  diameterOn z (firstWindow p) ≤ closeScale p.spatial (D p)/8
def halfPlus (p : Parameters) (y : R3) (z : Path) : Prop :=
  z 1 = y ∧ (∀ s : Time, 1/2 ≤ s.val → ‖z s-z 1‖ ≤ 20) ∧
  (∀ k ∈ Finset.Ico (halfMesh p) (2*halfMesh p), oscillation p z k ≤ D p ^ (1/12 : ℝ)) ∧
  (∑ k ∈ Finset.Ico (halfMesh p) (2*halfMesh p), (1+oscillation p z k)^3)/(halfMesh p : ℝ) ≤ 2*p.spatial.Creg ∧
  diameterOn z (lastWindow p) ≤ closeScale p.spatial (D p)/8
def eligible (p : Parameters) (s : SlabSample p) (i : Row p) : Prop :=
  (∀ k, k ≠ i → closeScale p.spatial (D p) < dist (s.1.1 i) (s.1.1 k)) ∧
  (∀ j, j ≠ s.2.1.val i → closeScale p.spatial (D p) < dist (s.1.2 (s.2.1.val i)) (s.1.2 j)) ∧
  halfMinus p (s.1.1 i) (pathOf p s i) ∧ halfPlus p (s.1.2 (s.2.1.val i)) (pathOf p s i)
def eligibleRows (p : Parameters) (s : SlabSample p) (v : Cell) : Finset (Row p) :=
  Finset.univ.filter (fun i => s.1.1 i ∈ cell v ∧ eligible p s i)
def listChoices (p : Parameters) (s : SlabSample p) (v : ActiveCell p) : Finset (LabelList p) :=
  if p.groups*p.perCell ≤ (eligibleRows p s v.val).card then
    (((eligibleRows p s v.val).toList.permutations.map
      (fun L => LabelList.mk (L.take (p.groups*p.perCell)))).toFinset) else {⟨[]⟩}
def listLaw (p : Parameters) (s : SlabSample p) (v : ActiveCell p) : Measure (LabelList p) :=
  ((listChoices p s v).card : ℝ≥0∞)⁻¹ • ∑ L ∈ listChoices p s v, Measure.dirac L
def allocationLaw (p : Parameters) (s : SlabSample p) : Measure (Allocation p) :=
  Measure.pi (listLaw p s)
def killedKernel (p : Parameters) (β : Duration) (X Y : Fin p.N → R3) : ℝ≥0∞ :=
  SFLean.Full.Defs.Paths.euclideanBridge p.N β X Y (SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω)
def symmetricKernel (p : Parameters) (β : Duration) (X Y : Fin p.N → R3) : ℝ≥0∞ :=
  (p.N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Row p), killedKernel p β X (fun i => Y (π i))
def rawSlab (p : Parameters) : Measure (SlabSample p) :=
  Measure.sum (fun π : Equiv.Perm (Row p) =>
    ((SFLean.Full.Defs.Paths.configurationLebesgue p.N).prod
      (SFLean.Full.Defs.Paths.configurationLebesgue p.N)).bind (fun yz =>
      symmetricKernel p (rest p) yz.2 yz.1 •
      (((SFLean.Full.Defs.Paths.euclideanBridge p.N (delta p) yz.1 (fun i => yz.2 (π i))).restrict
        (SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω)).map
          (fun z => (yz,(⟨π,π.bijective⟩,z))))))
def ordinarySlab (p : Parameters) : Measure (SlabSample p) :=
  ((p.N.factorial : ℝ≥0∞)*mass p.Ω p.N (side p) (r p) p.temperature)⁻¹ • rawSlab p
def markedSlab (p : Parameters) : Measure (Marked p) :=
  (ordinarySlab p).bind (fun s => (allocationLaw p s).map (fun L => (s,L)))
def retained (p : Parameters) (L : Allocation p) : Finset (Row p) :=
  Finset.univ.biUnion (fun v => (L v).entries.toFinset)
def groupRows (p : Parameters) (L : Allocation p) (a : ℕ) (v : ActiveCell p) : Finset (Row p) :=
  (((L v).entries.drop ((a-1)*p.perCell)).take p.perCell).toFinset
def expose (p : Parameters) (z : Marked p) : Exposed p :=
  (z.1.1,(fun i => decide (eligible p z.1 i),(z.2,fun i =>
    if i ∈ retained p z.2 then Sum.inl () else Sum.inr (z.1.2.1.val i,pathOf p z.1 i))))
def exposedLaw (p : Parameters) : Measure (Exposed p) := (markedSlab p).map (expose p)
def rows (p : Parameters) (E : Exposed p) : Finset (Row p) := retained p E.2.2.1
def slots (p : Parameters) (E : Exposed p) : Finset (Row p) :=
  Finset.univ.filter (fun j => ∀ i z, E.2.2.2 i ≠ Sum.inr (j,z))
def anchor (p : Parameters) (E : Exposed p) (i : Row p) : Cell :=
  if h : ∃ v : ActiveCell p, i ∈ (E.2.2.1 v).entries then h.choose.val else fun _ => 0
def avoidsFrozen (p : Parameters) (E : Exposed p) (z : Path) : Prop :=
  ∀ k j w, E.2.2.2 k = Sum.inr (j,w) → ∀ s : Time, r p < dist (z s) (w s)
def permitted (p : Parameters) (E : Exposed p) (i j : Row p) : Set Path :=
  {z | halfMinus p (E.1.1 i) z ∧ halfPlus p (E.1.2 j) z ∧ avoidsFrozen p E z}
def rowKernel (p : Parameters) (E : Exposed p) (i j : Row p) : Measure Path :=
  (bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)).restrict (permitted p E i j)
def cellDistance (v w : Cell) : ℕ := Finset.univ.sup (fun c => (v c-w c).natAbs)
def pass (p : Parameters) (E : Exposed p) (i k : Row p) (z w : Path) : Prop :=
  cellDistance (anchor p E i) (anchor p E k) ≤ 123 → ∀ s : Time, r p < dist (z s) (w s)
def frozenPath (p : Parameters) (E : Exposed p) (i : Row p) : Path :=
  match E.2.2.2 i with | Sum.inr (_,z) => z | Sum.inl _ => ContinuousMap.const Time 0
def matchesFrozen (p : Parameters) (E : Exposed p) (π : Equiv.Perm (Row p)) : Prop :=
  ∀ i j z, E.2.2.2 i = Sum.inr (j,z) → π i = j
def referenceRow (p : Parameters) (E : Exposed p) (π : Equiv.Perm (Row p)) (i : Row p) : Measure Path :=
  if i ∈ rows p E then rowKernel p E i (π i) else Measure.dirac (frozenPath p E i)
def pairCheck (p : Parameters) (E : Exposed p) (z : Row p → Path) : Prop :=
  ∀ i ∈ rows p E, ∀ k ∈ rows p E, i < k → pass p E i k (z i) (z k)
def joinRows (p : Parameters) (z : Row p → Path) : ConfigurationPath p.N := ⟨fun t i => z i t, by fun_prop⟩
def reconstruct (p : Parameters) (E : Exposed p) (π : Equiv.Perm (Row p)) (z : Row p → Path) : Marked p :=
  ((E.1,(⟨π,π.bijective⟩,joinRows p z)),E.2.2.1)
def matchingMeasure (p : Parameters) (E : Exposed p) (π : Equiv.Perm (Row p)) : Measure (Marked p) :=
  if matchesFrozen p E π then
    (((Measure.pi (referenceRow p E π)).restrict {z | pairCheck p E z}).map (reconstruct p E π)) else 0
def matchingRaw (p : Parameters) (E : Exposed p) : Measure (Marked p) := Measure.sum (matchingMeasure p E)
def Xi (p : Parameters) (E : Exposed p) : ℝ≥0∞ := matchingRaw p E univ
def defaultMarked (p : Parameters) : Marked p :=
  (((0,0),(⟨id,Function.bijective_id⟩,ContinuousMap.const Time 0)),fun _ => ⟨[]⟩)
def conditionalLaw (p : Parameters) (E : Exposed p) : Measure (Marked p) :=
  if Xi p E ≠ 0 ∧ Xi p E ≠ ⊤ then normalize (matchingRaw p E) else Measure.dirac (defaultMarked p)
def conditionalKernel (p : Parameters) : ProbabilityTheory.Kernel (Exposed p) (Marked p) :=
  Classical.epsilon (fun κ => ∀ E, κ E = conditionalLaw p E)
def selected (p : Parameters) (z : Marked p) : Prop :=
  z.1.2.2 ∈ SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω ∧
  (∀ i, pathOf p z.1 i 0 = z.1.1.1 i ∧ pathOf p z.1 i 1 = z.1.1.2 (z.1.2.1.val i)) ∧
  ∀ v, z.2 v ∈ listChoices p z.1 v
def attained (p : Parameters) (E : Exposed p) : Prop := ∃ z, selected p z ∧ expose p z = E

def minusExtension (z : Path) : Path := ⟨fun s => z (leftTime s), by unfold leftTime; fun_prop⟩
def plusExtension (z : Path) : Path := ⟨fun s => z (rightTime s), by unfold rightTime; fun_prop⟩
def pMinus (p : Parameters) (E : Exposed p) (i : Row p) (u : R3) : ℝ≥0∞ :=
  bridgeLaw p.t (E.1.1 i) u {z | halfMinus p (E.1.1 i) (minusExtension z) ∧
    ∀ k j w, E.2.2.2 k = Sum.inr (j,w) → ∀ s : Time, s.val ≤ 1/2 →
      r p < dist (minusExtension z s) (w s)}
def pPlus (p : Parameters) (E : Exposed p) (j : Row p) (u : R3) : ℝ≥0∞ :=
  if dist u (E.1.2 j) ≤ 20 then bridgeLaw p.t u (E.1.2 j)
    {z | halfPlus p (E.1.2 j) (plusExtension z) ∧
      ∀ k l w, E.2.2.2 k = Sum.inr (l,w) → ∀ s : Time, 1/2 ≤ s.val →
        r p < dist (plusExtension z s) (w s)} else 0
def accessible (p : Parameters) (E : Exposed p) (i j : Row p) : Prop :=
  ∀ w : Cell, target (anchor p E i) w → ENNReal.ofReal (99/100 : ℝ) ≤
    (leb.restrict (cell w)) {u | ENNReal.ofReal (9/10 : ℝ) ≤ pMinus p E i u*pPlus p E j u}
def accessibleCount (p : Parameters) (z : Marked p) (a : ℕ) (v : ActiveCell p) : ℕ :=
  ((groupRows p z.2 a v).filter (fun i => accessible p (expose p z) i (z.1.2.1.val i))).card
def vulnerable (p : Parameters) (mst a : ℕ) (z : Marked p) : Finset Cell :=
  (Finset.univ.filter (fun v : ActiveCell p => accessibleCount p z a v < mst+2)).image Subtype.val

abbrev SourceKey (p : Parameters) := Exposed p × (SFLean.Full.Defs.Paths.PermCode p.N × (Row p → Path))
def sourceKey (p : Parameters) (i : Row p) (z : Marked p) : SourceKey p :=
  (expose p z,(z.1.2.1,fun k => if k = i then ContinuousMap.const Time 0 else pathOf p z.1 k))
def sourceRowRaw (p : Parameters) (i : Row p) (e : SourceKey p) : Measure Path :=
  (rowKernel p e.1 i (e.2.1.val i)).restrict
    {w | ∀ k ∈ rows p e.1, k ≠ i → pass p e.1 i k w (e.2.2 k)}
def sourceRowLaw (p : Parameters) (i : Row p) (e : SourceKey p) : Measure Path :=
  if sourceRowRaw p i e univ ≠ 0 ∧ sourceRowRaw p i e univ ≠ ⊤ then
    normalize (sourceRowRaw p i e) else Measure.dirac (ContinuousMap.const Time 0)
def sourceRowKernel (p : Parameters) (i : Row p) : ProbabilityTheory.Kernel (SourceKey p) Path :=
  Classical.epsilon (fun κ => ∀ e, κ e = sourceRowLaw p i e)


end SFLean.Full.NCRI.Local
