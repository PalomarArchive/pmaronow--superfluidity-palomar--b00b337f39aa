module

public import SFLean.W.CFD.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD
open SFLean.Full.Contrib SFLean.Full.Contrib.CFD SFLean.Full.Thermal.Energy

theorem inCell_iff_index (q : SUPC.Job) (v : Site) (x : Point) :
    Thermal.Slab.inCell (SUPC.native q).geometry v (pointEquiv x) ↔
      cellIndex (energy q).geometry x = v := by
  change (∀ c, x c - (v c : ℝ) ∈ Ico (-1/2 : ℝ) (1/2)) ↔
    (fun c => ⌊x c + 1/2⌋) = v
  rw [funext_iff]
  apply forall_congr'
  intro c
  rw [Int.floor_eq_iff]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor <;> linarith

theorem CellDictionaryStatement_holds : CFD.CellDictionaryStatement := by
  classical
  intro q J A
  refine ⟨fun v _ => trivial, ?_⟩
  intro X
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  unfold Thermal.Slab.count cellCount
  congr 1
  apply Finset.filter_congr
  intro i _
  exact inCell_iff_index q v (X i)

end SFLean.Full.W.CFD
