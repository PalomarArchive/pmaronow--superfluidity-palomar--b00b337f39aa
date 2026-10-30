module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Extension
public import SFLean.Full.Contrib.CC01.Model.Concrete.Budgets
public import SFLean.W.LNX044.HalfProbabilities
public import SFLean.W.LNX045.RowLaw
public import SFLean.Full.Routes.ConsumerBridge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def routeCellEquiv : Cell ≃ SFLean.Full.Routes.Vertex := (SFLean.Full.Routes.cellEquiv 0).symm

def codedAnchor (p : Parameters) (E : Exposed p) (n : ℕ) : SFLean.Full.Routes.Vertex :=
  if hn : n < p.N then routeCellEquiv (anchor p E ⟨n, hn⟩)
    else routeCellEquiv (fun _ => 0)

def codedGroup (p : Parameters) (E : Exposed p) (n : ℕ) : ℕ :=
  if hn : n < p.N then groupIndex p E ⟨n, hn⟩ else 0

def codedAccess (p : Parameters) (E : Exposed p) (n m : ℕ) : Bool :=
  if hn : n < p.N then if hm : m < p.N then
    decide (accessible p E ⟨n, hn⟩ ⟨m, hm⟩) else false else false

def codedPermitted (p : Parameters) (E : Exposed p) (n m : ℕ) : Set (Path) :=
  if hn : n < p.N then if hm : m < p.N then
    permitted p E ⟨n, hn⟩ ⟨m, hm⟩ else ∅ else ∅

def codedCheck (p : Parameters) (E : Exposed p) (n m : ℕ) : Set (Path × Path) :=
  if hn : n < p.N then if hm : m < p.N then
    {z | pass p E ⟨n, hn⟩ ⟨m, hm⟩ z.1 z.2} else ∅ else ∅

def singleKernel (p : Parameters) (hs : standing p) (n m : ℕ) :
    ProbabilityTheory.Kernel (Exposed p) (Path) :=
  if hn : n < p.N then if hm : m < p.N then
    ⟨fun E => rowKernel p E ⟨n, hn⟩ ⟨m, hm⟩,
      SFLean.Full.W.LNX039.measurable_rowKernel p _ _⟩ else 0 else 0

def codedKernel (p : Parameters) (hs : standing p) :
    ProbabilityTheory.Kernel ((Exposed p × ℕ) × ℕ) (Path) where
  toFun z := singleKernel p hs z.1.2 z.2 z.1.1
  measurable' := measurable_from_prod_countable_left fun m =>
    measurable_from_prod_countable_left fun n => (singleKernel p hs n m).measurable

theorem codedKernel_apply (p : Parameters) (hs : standing p) (E : Exposed p) (i j : Row p) :
    codedKernel p hs ((E, i.val), j.val) = rowKernel p E i j := by
  change singleKernel p hs i.val j.val E = _
  rw [singleKernel, dite_eq_left i.isLt, dite_eq_left j.isLt]
  rfl

theorem measurable_codedGroup (p : Parameters) (n : ℕ) :
    Measurable (fun E => codedGroup p E n) := by
  letI : Countable (LabelList p) := SFLean.Full.W.LNX041.labelList_countable p
  by_cases hn : n < p.N
  · simp only [codedGroup, dite_eq_left hn]
    let f : Allocation p → ℕ := fun L => groupIndex p ((0,0),(fun _ => false,L,fun _ => Sum.inl ())) ⟨n,hn⟩
    exact (measurable_of_countable f).comp measurable_snd.snd.fst
  · simp only [codedGroup, dite_eq_right hn]
    exact measurable_const

theorem measurable_codedAnchor (p : Parameters) (n : ℕ) : Measurable (fun E => codedAnchor p E n) := by
  by_cases hn : n < p.N
  · simp only [codedAnchor, dite_eq_left hn]
    exact (measurable_of_countable (routeCellEquiv)).comp
      (SFLean.Full.W.LNX039.measurable_anchor p ⟨n, hn⟩)
  · simp only [codedAnchor, dite_eq_right hn]
    exact measurable_const

theorem measurable_codedAccess (p : Parameters) (hs : standing p) (n m : ℕ) :
    Measurable (fun E => codedAccess p E n m) := by
  by_cases hn : n < p.N <;> by_cases hm : m < p.N
  · simp only [codedAccess, dite_eq_left hn, dite_eq_left hm]
    apply measurable_to_bool
    convert SFLean.Full.W.LNX044.accessible_measurable p ⟨n,hn⟩ ⟨m,hm⟩ using 1
    ext E
    simp
  all_goals simp only [codedAccess, hn, hm, dite_false, dite_true] <;> exact measurable_const

theorem measurable_codedPermitted (p : Parameters) (hs : standing p) (n m : ℕ) :
    MeasurableSet {z : Exposed p × Path | z.2 ∈ codedPermitted p z.1 n m} := by
  by_cases hn : n < p.N <;> by_cases hm : m < p.N
  · simpa only [codedPermitted, dite_eq_left hn, dite_eq_left hm] using
      SFLean.Full.W.LNX039.measurable_permitted p ⟨n,hn⟩ ⟨m,hm⟩
  all_goals simp [codedPermitted, hn, hm]

theorem measurable_codedCheck (p : Parameters) (hs : standing p) (n m : ℕ) :
    MeasurableSet {z : Exposed p × (Path × Path) | z.2 ∈ codedCheck p z.1 n m} := by
  by_cases hn : n < p.N <;> by_cases hm : m < p.N
  · simpa only [codedCheck, dite_eq_left hn, dite_eq_left hm, Set.mem_setOf_eq] using
      SFLean.Full.W.LNX045.measurableSet_pass p ⟨n,hn⟩ ⟨m,hm⟩
  all_goals simp [codedCheck, hn, hm]

def matchingCode (p : Parameters) (q : Coordinates p) (n : ℕ) : ℕ :=
  if hn : n < p.N then
    if (⟨n,hn⟩ : Row p) ∈ rowSet p q.val.1 then (q.val.2.1 ⟨n,hn⟩).val
      else frozenSlot p q.val.1 ⟨n,hn⟩ else 0

def pathsCode (p : Parameters) (q : Coordinates p) (n : ℕ) : Path :=
  if hn : n < p.N then
    if (⟨n,hn⟩ : Row p) ∈ rowSet p q.val.1 then q.val.2.2 ⟨n,hn⟩
      else frozenPath p q.val.1 ⟨n,hn⟩ else 0

theorem measurable_matchingCode (p : Parameters) (n : ℕ) : Measurable (fun q => matchingCode p q n) := by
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

theorem measurable_pathsCode (p : Parameters) (n : ℕ) : Measurable (fun q => pathsCode p q n) := by
  by_cases hn : n < p.N
  · simp only [pathsCode, dite_eq_left hn]
    apply Measurable.ite
    · exact (measurableSet_mem_finset (⟨n,hn⟩ : Row p)).preimage
        ((measurable_rowSet p).comp (measurable_fst.comp measurable_subtype_coe))
    · exact (measurable_pi_apply (⟨n,hn⟩ : Row p)).comp (measurable_snd.snd.comp measurable_subtype_coe)
    · exact (SFLean.Full.W.LNX039.measurable_frozenPath p ⟨n,hn⟩).comp
        (measurable_fst.comp measurable_subtype_coe)
  · simp only [pathsCode, dite_eq_right hn]
    exact measurable_const

end SFLean.Full.Contrib.CC01.Model.Concrete
