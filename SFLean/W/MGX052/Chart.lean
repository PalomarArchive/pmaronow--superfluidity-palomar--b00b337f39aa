module

public import SFLean.W.MGX052.FreePairing
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH025.KernelBorel

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX052
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem cell_coord_ne_zero (p : Problem) (X : State p) (hX : X ∈ cell p.N p.M)
    (i : Fin p.N) (c : Fin 3) : X i c ≠ 0 := by
  obtain ⟨Y, hY, rfl⟩ := hX
  intro hz
  have hy := hY i c
  have he := (AddCircle.coe_eq_zero_iff_of_mem_Ico
    (show Y i c ∈ Ico 0 p.M.val from ⟨hy.1.le, hy.2⟩)).mp hz
  exact hy.1.ne' he

theorem representative_continuousOn_cell (p : Problem) :
    ContinuousOn (Paths.representative p.N p.M) (cell p.N p.M) := by
  let : Fact (0 < p.M.val) := ⟨p.M.property⟩
  intro X hX
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp
  apply continuousAt_pi.mpr
  intro c
  change ContinuousAt (fun Y : State p => (AddCircle.equivIco p.M.val 0 (Y i c)).val) X
  have heval : Continuous (fun Y : State p => Y i c) :=
    (continuous_apply c).comp (continuous_apply i)
  exact continuousAt_subtype_val.comp
    ((AddCircle.continuousAt_equivIco p.M.val 0 (cell_coord_ne_zero p X hX i c)).comp
      (x := X) heval.continuousAt)

theorem representative_path_continuous (p : Problem) (hp : Valid p) (x : Path p)
    (hx : x ∈ survival p) : Continuous (fun s => Paths.representative p.N p.M (x s)) :=
  (representative_continuousOn_cell p).comp_continuous x.continuous
    (fun s => hp.2.2.1 (subset_closure (hx s)))

theorem chartPath_apply (p : Problem) (hp : Valid p) (x : Path p)
    (hx : x ∈ survival p) (s : Paths.Time) :
    chartPath p x s = Paths.representative p.N p.M (x s) := by
  simp only [chartPath, dite_eq_left (representative_path_continuous p hp x hx), ContinuousMap.coe_mk]

theorem representative_project (p : Problem) (X : State p) (i : Fin p.N) (c : Fin 3) :
    ((Paths.representative p.N p.M X i c : ℝ) : AddCircle p.M.val) = X i c := by
  let : Fact (0 < p.M.val) := ⟨p.M.property⟩
  change ((AddCircle.equivIco p.M.val 0 (X i c)).val : AddCircle p.M.val) = X i c
  exact AddCircle.coe_equivIco

theorem chart_trajectory (p : Problem) (hp : Valid p) (t : ℝ)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) (X : State p)
    (hw : ∀ d, w d Paths.zeroTime = 0) (hx : trajectory p t w X ∈ survival p) :
    chartPath p (trajectory p t w X) =
      euclideanTrajectory p.N t (Paths.representative p.N p.M X) w := by
  have hinit : trajectory p t w X Paths.zeroTime = X := by
    ext i c
    simp [trajectory, hw]
  have hcoord (i : Fin p.N) (c : Fin 3) :
      (fun s => Paths.representative p.N p.M (trajectory p t w X s) i c) =
      fun s => Paths.representative p.N p.M X i c + Real.sqrt (2 * t) * w (i, c) s := by
    apply (AddCircle.isCoveringMap_coe p.M.val).eq_of_comp_eq
      (a := Paths.zeroTime)
    · exact ((PiLp.continuous_apply 2 _ c).comp
        ((continuous_apply i).comp (representative_path_continuous p hp _ hx)))
    · fun_prop
    · funext s
      change ((Paths.representative p.N p.M (trajectory p t w X s) i c : ℝ) :
        AddCircle p.M.val) =
        ((Paths.representative p.N p.M X i c + Real.sqrt (2 * t) * w (i, c) s : ℝ) :
          AddCircle p.M.val)
      rw [representative_project, AddCircle.coe_add, representative_project]
      rfl
    · rw [hinit, hw, mul_zero, add_zero]
  ext s i c
  rw [chartPath_apply p hp _ hx]
  exact congrFun (hcoord i c) s

theorem measurable_surviving_phase (p : Problem) (hp : Valid p) (u : Hilbert p) :
    Measurable ((survival p).indicator (fun x : Path p =>
      (inner ℝ p.field (pathArea p x)) ^ 2 * ‖u (x Paths.zeroTime)‖ ^ 2)) := by
  classical
  apply measurable_of_restrict_of_restrict_compl (survivalMeasurable p hp)
  · have hpart (i : Fin p.N) : Continuous (fun x : survival p =>
        Paths.containerParticlePath p.N (chartPath p x.val) i) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : survival p × Paths.Time => chartPath p z.1.val z.2 i)
      have heq : (fun z : survival p × Paths.Time => chartPath p z.1.val z.2 i) =
          fun z => Paths.representative p.N p.M (z.1.val z.2) i := by
        funext z
        rw [chartPath_apply p hp z.1.val z.1.property]
      rw [heq]
      apply (continuous_apply i).comp
      exact (representative_continuousOn_cell p).comp_continuous
        (by fun_prop) (fun z => hp.2.2.1 (subset_closure (z.1.property z.2)))
    have harea : Measurable (fun x : survival p => pathArea p x.val) := by
      apply Finset.measurable_fun_sum
      intro i _
      exact (SFLean.Full.W.PATH007.AreaBorelStatement_holds p.center).1.comp (hpart i).measurable
    have hweight : Measurable (fun x : survival p => ‖u (x.val Paths.zeroTime)‖ ^ 2) :=
      ((Lp.stronglyMeasurable u).measurable.comp
        ((ContinuousMap.measurable_eval Paths.zeroTime).comp measurable_subtype_coe)).norm.pow_const 2
    have hfull : Measurable (fun x : survival p =>
        (inner ℝ p.field (pathArea p x.val)) ^ 2 * ‖u (x.val Paths.zeroTime)‖ ^ 2) :=
      ((measurable_const.inner harea).pow_const 2).mul hweight
    convert hfull using 1
    funext x
    exact indicator_of_mem x.property _
  · have heq : (survival p)ᶜ.domRestrict ((survival p).indicator (fun x : Path p =>
        (inner ℝ p.field (pathArea p x)) ^ 2 * ‖u (x Paths.zeroTime)‖ ^ 2)) = fun _ => 0 := by
      funext x
      exact indicator_of_notMem x.property _
    rw [heq]
    exact measurable_const

end SFLean.Full.W.MGX052
