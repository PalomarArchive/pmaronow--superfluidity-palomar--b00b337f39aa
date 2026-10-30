module

public import SFLean.Full.Magnetic.OpenSetNodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Topology

namespace SFLean.Full.W.MGX077
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem cell_eq_nonzero (N : ℕ) (M : Length) :
    cell N M = {X | ∀ i c, X i c ≠ 0} := by
  let : Fact (0 < M.val) := ⟨M.property⟩
  let e := AddCircle.openPartialHomeomorphCoe M.val (0 : ℝ)
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩ i c
    exact (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (Ioo_subset_Ico_self (hY i c))).not.mpr (hY i c).1.ne'
  · intro hX
    refine ⟨Paths.representative N M X, ?_, ?_⟩
    · intro i c
      simpa [e, Paths.representative, AddCircle.equivIco] using e.map_target (hX i c)
    · ext i c
      exact AddCircle.coe_equivIco (p := M.val) (a := 0)

theorem cell_isOpen (N : ℕ) (M : Length) : IsOpen (cell N M) := by
  rw [cell_eq_nonzero]
  have he : {X : Paths.Configuration N M | ∀ i c, X i c ≠ 0} =
      ⋂ i, ⋂ c, {X | X i c ≠ 0} := by ext X; simp
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun c =>
    isOpen_ne.preimage (by fun_prop)

theorem projectConfiguration_injOn (N : ℕ) (M : Length) :
    Set.InjOn (Paths.projectConfiguration N M) (interiorCube N M) := by
  let : Fact (0 < M.val) := ⟨M.property⟩
  intro X hX Y hY h
  funext i
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  funext c
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := M.val) (a := (0 : ℝ))
    (by simpa using Ioo_subset_Ico_self (hX i c))
    (by simpa using Ioo_subset_Ico_self (hY i c))).mp
    (congrFun (congrFun h i) c)

theorem representative_continuous_of_nonzero (p : Problem) (x : Path p)
    (h : ∀ s i c, x s i c ≠ 0) :
    Continuous (fun s => Paths.representative p.N p.M (x s)) := by
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro c
  let : Fact (0 < p.M.val) := ⟨p.M.property⟩
  have hcoord : Continuous (fun s : Paths.Time => x s i c) := by fun_prop
  exact continuous_iff_continuousAt.mpr fun s =>
    continuousAt_subtype_val.comp
      ((AddCircle.continuousAt_equivIco p.M.val 0 (h s i c)).comp
        (f := fun s : Paths.Time => x s i c) hcoord.continuousAt)

theorem chartPath_eq_representative (p : Problem) (x : Path p)
    (hx : x ∈ survival p) (hp : Valid p) (s : Paths.Time) :
    chartPath p x s = Paths.representative p.N p.M (x s) := by
  have hc := representative_continuous_of_nonzero p x (by
    intro t i c
    have hm := hp.2.2.1 (subset_closure (hx t))
    rw [cell_eq_nonzero] at hm
    exact hm i c)
  simp only [chartPath, dite_eq_left hc, ContinuousMap.coe_mk]

theorem R01CellStatement_holds : SFLean.Full.Magnetic.R01CellStatement := by
  intro N M
  refine ⟨cell_isOpen N M, projectConfiguration_injOn N M, ?_⟩
  intro p _ _ x hx hp s
  exact chartPath_eq_representative p x hx hp s

end SFLean.Full.W.MGX077
