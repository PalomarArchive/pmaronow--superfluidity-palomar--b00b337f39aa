module

public import SFLean.W.CC01.Adapter.LegalExtension
public import SFLean.W.LTX021.Bridges
public import SFLean.W.LTX009.HalfEvents
public import SFLean.W.LTX037.EventBounds
public import SFLean.W.F2LTO004.HalfProbabilities
public import SFLean.W.F2LTO005.Access
public import SFLean.W.PATH024.Geometry

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Adapter.Complete
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

def codedAnchor (p : SlabParams) (E : Exposed p) (n : ℕ) : SFLean.Full.Routes.Cell p.K.val :=
  if hn : n < p.N then originalCellEquiv p (anchor p E ⟨n, hn⟩)
    else originalCellEquiv p (fun _ => ⟨0, p.K.property⟩)

def codedGroup (p : SlabParams) (E : Exposed p) (n : ℕ) : ℕ :=
  if hn : n < p.N then groupIndex p E ⟨n, hn⟩ else 0

def codedAccess (p : SlabParams) (E : Exposed p) (n m : ℕ) : Bool :=
  if hn : n < p.N then if hm : m < p.N then
    decide (accessibleV2 p E ⟨n, hn⟩ ⟨m, hm⟩) else false else false

def codedPermitted (p : SlabParams) (E : Exposed p) (n m : ℕ) : Set (RowPath p) :=
  if hn : n < p.N then if hm : m < p.N then
    permitted p E ⟨n, hn⟩ ⟨m, hm⟩ else ∅ else ∅

def codedCheck (p : SlabParams) (E : Exposed p) (n m : ℕ) : Set (RowPath p × RowPath p) :=
  if hn : n < p.N then if hm : m < p.N then
    {z | pass p E ⟨n, hn⟩ ⟨m, hm⟩ z.1 z.2} else ∅ else ∅

def singleKernel (p : SlabParams) (hs : standing p) (n m : ℕ) :
    ProbabilityTheory.Kernel (Exposed p) (RowPath p) :=
  if hn : n < p.N then if hm : m < p.N then
    ⟨fun E => rowKernel p E ⟨n, hn⟩ ⟨m, hm⟩,
      SFLean.Full.W.LTX021.measurable_rowKernel
        SFLean.Full.W.LTX009.HalfEventsBorelStatement_holds p hs _ _⟩ else 0 else 0

def codedKernel (p : SlabParams) (hs : standing p) :
    ProbabilityTheory.Kernel ((Exposed p × ℕ) × ℕ) (RowPath p) where
  toFun z := singleKernel p hs z.1.2 z.2 z.1.1
  measurable' := measurable_from_prod_countable_left fun m =>
    measurable_from_prod_countable_left fun n => (singleKernel p hs n m).measurable

theorem codedKernel_apply (p : SlabParams) (hs : standing p) (E : Exposed p) (i j : Row p) :
    codedKernel p hs ((E, i.val), j.val) = rowKernel p E i j := by
  change singleKernel p hs i.val j.val E = _
  rw [singleKernel, dite_eq_left i.isLt, dite_eq_left j.isLt]
  rfl

theorem measurable_codedGroup (p : SlabParams) (n : ℕ) :
    Measurable (fun E => codedGroup p E n) := by
  letI : Countable (LabelList p) := SFLean.Full.W.LTX012.labelList_countable p
  by_cases hn : n < p.N
  · simp only [codedGroup, dite_eq_left hn]
    let f : Allocation p → ℕ := fun L => groupIndex p ((0,0),(fun _ => false,L,fun _ => Sum.inl ())) ⟨n,hn⟩
    exact (measurable_of_countable f).comp measurable_snd.snd.fst
  · simp only [codedGroup, dite_eq_right hn]
    exact measurable_const

theorem measurable_codedAnchor (p : SlabParams) (n : ℕ) : Measurable (fun E => codedAnchor p E n) := by
  by_cases hn : n < p.N
  · simp only [codedAnchor, dite_eq_left hn]
    exact (measurable_of_countable (originalCellEquiv p)).comp
      (SFLean.Full.W.LTX021.measurable_anchor p ⟨n, hn⟩)
  · simp only [codedAnchor, dite_eq_right hn]
    exact measurable_const

theorem measurable_codedAccess (p : SlabParams) (hs : standing p) (n m : ℕ) :
    Measurable (fun E => codedAccess p E n m) := by
  by_cases hn : n < p.N <;> by_cases hm : m < p.N
  · simp only [codedAccess, dite_eq_left hn, dite_eq_left hm]
    apply measurable_to_bool
    convert SFLean.Full.W.F2LTO005.measurable_accessible
      SFLean.Full.W.F2LTO004.HalfProbabilitiesBorelStatementV2_holds
      SFLean.Full.W.LTX009.HalfEventsBorelStatement_holds
      SFLean.Full.W.PATH024.measurable_euclideanBridge p hs ⟨n,hn⟩ ⟨m,hm⟩ using 1
    ext E
    simp
  all_goals simp only [codedAccess, hn, hm, dite_false, dite_true] <;> exact measurable_const

theorem measurable_codedPermitted (p : SlabParams) (hs : standing p) (n m : ℕ) :
    MeasurableSet {z : Exposed p × RowPath p | z.2 ∈ codedPermitted p z.1 n m} := by
  by_cases hn : n < p.N <;> by_cases hm : m < p.N
  · simpa only [codedPermitted, dite_eq_left hn, dite_eq_left hm] using
      (SFLean.Full.W.LTX009.HalfEventsBorelStatement_holds p hs).2.2 ⟨n,hn⟩ ⟨m,hm⟩
  all_goals simp [codedPermitted, hn, hm]

attribute [local irreducible] anchor cellDist SFLean.Full.Defs.Paths.torusDistance

theorem measurable_codedCheck (p : SlabParams) (hs : standing p) (n m : ℕ) :
    MeasurableSet {z : Exposed p × (RowPath p × RowPath p) | z.2 ∈ codedCheck p z.1 n m} := by
  by_cases hn : n < p.N <;> by_cases hm : m < p.N
  · simp only [codedCheck, dite_eq_left hn, dite_eq_left hm, Set.mem_setOf_eq]
    have ha : Measurable (fun E : Exposed p =>
        (anchor p E ⟨n,hn⟩, anchor p E ⟨m,hm⟩)) :=
      (SFLean.Full.W.LTX021.measurable_anchor p ⟨n,hn⟩).prodMk
        (SFLean.Full.W.LTX021.measurable_anchor p ⟨m,hm⟩)
    have hd : MeasurableSet {z : Exposed p × (RowPath p × RowPath p) |
        cellDist p (anchor p z.1 ⟨n,hn⟩) (anchor p z.1 ⟨m,hm⟩) ≤ 123} :=
      (Set.to_countable {v : Cell p × Cell p | cellDist p v.1 v.2 ≤ 123}).measurableSet.preimage
        (ha.comp measurable_fst)
    change MeasurableSet {z : Exposed p × (RowPath p × RowPath p) |
      cellDist p (anchor p z.1 ⟨n,hn⟩) (anchor p z.1 ⟨m,hm⟩) ≤ 123 →
        ∀ s, r p < SFLean.Full.Defs.Paths.torusDistance (side p) (z.2.1 s) (z.2.2 s)}
    exact hd.imp ((SFLean.Full.W.LTX021.measurableSet_avoidance p).preimage measurable_snd)
  all_goals simp [codedCheck, hn, hm]

def matchingCode (p : SlabParams) (q : Coordinates p) (n : ℕ) : ℕ :=
  if hn : n < p.N then
    if (⟨n,hn⟩ : Row p) ∈ rowSet p q.val.1 then (q.val.2.1 ⟨n,hn⟩).val
      else frozenSlot p q.val.1 ⟨n,hn⟩ else 0

def pathsCode (p : SlabParams) (q : Coordinates p) (n : ℕ) : RowPath p :=
  if hn : n < p.N then
    if (⟨n,hn⟩ : Row p) ∈ rowSet p q.val.1 then q.val.2.2 ⟨n,hn⟩
      else frozenPath p q.val.1 ⟨n,hn⟩ else 0

theorem measurable_matchingCode (p : SlabParams) (n : ℕ) : Measurable (fun q => matchingCode p q n) := by
  by_cases hn : n < p.N
  · simp only [matchingCode, dite_eq_left hn]
    apply Measurable.ite
    · exact (measurableSet_mem_finset (⟨n,hn⟩ : Row p)).preimage
        ((measurable_rowSet p).comp (measurable_fst.comp measurable_subtype_coe))
    · exact (measurable_of_countable Fin.val).comp
        ((measurable_pi_apply (⟨n,hn⟩ : Row p)).comp (measurable_snd.fst.comp measurable_subtype_coe))
    · exact (measurable_frozenSlot p ⟨n,hn⟩).comp (measurable_fst.comp measurable_subtype_coe)
  · simp only [matchingCode, dite_eq_right hn]
    exact measurable_const

theorem measurable_pathsCode (p : SlabParams) (n : ℕ) : Measurable (fun q => pathsCode p q n) := by
  by_cases hn : n < p.N
  · simp only [pathsCode, dite_eq_left hn]
    apply Measurable.ite
    · exact (measurableSet_mem_finset (⟨n,hn⟩ : Row p)).preimage
        ((measurable_rowSet p).comp (measurable_fst.comp measurable_subtype_coe))
    · exact (measurable_pi_apply (⟨n,hn⟩ : Row p)).comp (measurable_snd.snd.comp measurable_subtype_coe)
    · exact (SFLean.Full.W.LTX021.measurable_frozenPath p ⟨n,hn⟩).comp
        (measurable_fst.comp measurable_subtype_coe)
  · simp only [pathsCode, dite_eq_right hn]
    exact measurable_const

end SFLean.Full.W.CC01.Adapter.Complete
