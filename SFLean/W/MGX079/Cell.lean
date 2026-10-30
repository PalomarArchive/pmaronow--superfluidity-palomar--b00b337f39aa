module

public import SFLean.W.MGX079.Killing

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX079
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem cell_eq (N : ℕ) (M : Length) :
    cell N M = {X | ∀ i c, X i c ≠ 0} := by
  letI : Fact (0 < M.val) := ⟨M.property⟩
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩ i c hz
    have hz' : ((Y i c : ℝ) : AddCircle M.val) = ((0 : ℝ) : AddCircle M.val) := hz
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (p := M.val) (a := 0)
      ⟨(hY i c).1.le, by simpa using (hY i c).2⟩
      ⟨le_rfl, by simpa using M.property⟩).mp hz'
    exact (hY i c).1.ne' he
  · intro hX
    refine ⟨Paths.representative N M X, ?_, project_representative N M X⟩
    intro i c
    have h := (AddCircle.equivIco M.val 0 (X i c)).property
    have hn : (AddCircle.equivIco M.val 0 (X i c)).val ≠ 0 := by
      intro hz
      apply hX i c
      rw [← AddCircle.coe_equivIco (p := M.val) (a := 0) (y := X i c), hz]
      rfl
    change (AddCircle.equivIco M.val 0 (X i c)).val ∈ Ioo 0 M.val
    exact ⟨lt_of_le_of_ne h.1 hn.symm, by simpa only [zero_add] using h.2⟩

theorem R01CellStatement_holds : SFLean.Full.Magnetic.R01CellStatement := by
  intro N M
  refine ⟨?_, ?_, ?_⟩
  · rw [cell_eq]
    have he : {X : Paths.Configuration N M | ∀ i c, X i c ≠ 0} =
        ⋂ i, ⋂ c, {X : Paths.Configuration N M | X i c ≠ 0} := by
      ext X
      simp only [mem_setOf_eq, mem_iInter]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun c =>
      isOpen_ne.preimage (by fun_prop)
  · intro X hX Y hY he
    rw [← representative_project N M X hX, ← representative_project N M Y hY, he]
  · intro p hN hM x hx hp
    subst N M
    have hc : Continuous (fun s => Paths.representative p.N p.M (x s)) := by
      apply continuous_pi
      intro i
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro c
      apply continuous_iff_continuousAt.mpr
      intro s
      have hn : x s i c ≠ 0 :=
        (cell_eq p.N p.M ▸ hp.2.2.1 (subset_closure (hx s))) i c
      have hcoord : ContinuousAt (fun t : Paths.Time => x t i c) s := by fun_prop
      have hh := (AddCircle.continuousAt_equivIco (hp := ⟨p.M.property⟩) p.M.val 0 hn).comp
        (f := fun t : Paths.Time => x t i c) hcoord
      exact continuousAt_subtype_val.comp (f := fun t : Paths.Time =>
        AddCircle.equivIco (hp := ⟨p.M.property⟩) p.M.val 0 (x t i c)) hh
    intro s
    simp only [chartPath, dif_pos hc]
    rfl

end SFLean.Full.W.MGX079
