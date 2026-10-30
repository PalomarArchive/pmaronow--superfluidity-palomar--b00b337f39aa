module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Seed
public import SFLean.W.LNX045.Slice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem fiber_laws (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Coordinates d.parameters) (E : Exposed d.parameters) :
    SFLean.Surgery.FiberLaws ((seed d hs e).fiber E) := by
  let p := d.parameters
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact SFLean.Full.W.LNX039.finite_rowKernel p E i.val j.val
  · intro i j
    exact (SFLean.Full.W.LNX039.measurable_permitted p i.val j.val).preimage
      (measurable_const.prodMk measurable_id)
  · intro i j
    have hm := (SFLean.Full.W.LNX039.measurable_permitted p i.val j.val).preimage
      ((measurable_const (a := E)).prodMk measurable_id)
    change MeasurableSet (permitted p E i.val j.val) at hm
    change rowKernel p E i.val j.val (permitted p E i.val j.val)ᶜ = 0
    rw [rowKernel, Measure.restrict_apply hm.compl]
    simp
  · intro i k
    change MeasurableSet {z : Path × Path | pass p E i.val k.val z.1 z.2}
    have hh := (SFLean.Full.W.LNX045.measurableSet_pass p i.val k.val).preimage
      ((measurable_const (a := E)).prodMk (measurable_id (α := Path × Path)))
    convert hh using 1
    ext z
    rfl
  · intro i k w z
    change pass p E i.val k.val w z ↔ pass p E k.val i.val z w
    exact SFLean.Full.W.LNX045.pass_swap p E i.val k.val w z

theorem cellRows_card (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Coordinates d.parameters) (E : Exposed d.parameters)
    (a : ℕ) (v : Cell) :
    (SFLean.Surgery.cellRows ((seed d hs e).rows E) a (routeCellEquiv v)).card =
      ((rowSet d.parameters E).filter
        (fun i => anchor d.parameters E i = v ∧ groupIndex d.parameters E i = a)).card := by
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    have hh : routeCellEquiv (anchor d.parameters E i.val) = routeCellEquiv v ∧
        groupIndex d.parameters E i.val = a := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨i.property, routeCellEquiv.injective hh.1, hh.2⟩
  · intro i hi j hj he
    exact Subtype.ext he
  · intro i hi
    obtain ⟨hir, hiv, hig⟩ := Finset.mem_filter.mp hi
    refine ⟨⟨i, hir⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg routeCellEquiv hiv, hig⟩

theorem row_laws (d : Context) (hd : d.ready)
    (e : Marked d.parameters ≃ᵐ Coordinates d.parameters) (E : Exposed d.parameters) :
    SFLean.Surgery.RowLaws ((seed d (d.standing hd) e).rows E) := by
  have hb := group_bounds _ _ hd.1.1.1
  refine ⟨hb.2.1, hb.1, ?_⟩
  intro a v
  obtain ⟨w, rfl⟩ := routeCellEquiv.surjective v
  rw [cellRows_card]
  exact group_budget d.parameters (by change 0 < d.choices.M; omega) E a w

end SFLean.Full.Contrib.CC01.Model.Concrete
