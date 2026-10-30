module

public import SFLean.W.LTX043.Geometry

@[expose] public section

namespace SFLean.Full.W.LTX043

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem RangeStatement_holds : SFLean.Full.Torus.RangeStatement := by
  intro hhalf _ p _ E hE i hi j _ ω hω s
  have hstart := in_cell_distance_le_one p (anchor p E i) (E.1.1 i) (hE.2.2 i hi)
  have hpath : torusDistance (side p) (ω s) (ω zeroTime) ≤ 60 := by
    rw [← lift_projects p ω s, ← lift_projects p ω zeroTime]
    exact (torus_project_le _ _ _).trans ((hhalf p _ _ ω hω.1 hω.2.1).2 s)
  rw [← hω.1.1] at hstart
  exact (torus_distance_triangle _ _ _ _).trans
    ((add_le_add hpath hstart).trans (by norm_num))

end SFLean.Full.W.LTX043
