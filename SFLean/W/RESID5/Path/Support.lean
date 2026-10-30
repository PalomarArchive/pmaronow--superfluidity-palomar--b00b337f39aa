module

public import SFLean.W.RESID319.Maps
public import SFLean.W.AFD08.Rows

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID5.Path
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

theorem labelledKernel_zero_of_endpoint (q : SUPT.Job) (J : ℕ)
    (W : Defs.Paths.R3 → ℝ) (X Y : Config J)
    (h : OAI.HardSphere.project J (SUPT.length q) X ∉
          Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J) ∨
         OAI.HardSphere.project J (SUPT.length q) Y ∉
          Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J)) :
    labelledKernel q J W X Y = 0 := by
  let g := (SUPT.native q).geometry
  let r := Thermal.Slab.radius (SUPT.native q)
  let t := Thermal.Slab.beta (SUPT.native q) / 2
  have hx : configEquiv J X ∉ Thermal.Slab.allowed g J r ∨
      configEquiv J Y ∉ Thermal.Slab.allowed g J r := by
    rcases h with h | h
    · left
      intro ha
      exact h ((RESID319.labelledAllowed_project q J X).mpr
        ((AFD08.allowed_configEquiv q J X).mp ha))
    · right
      intro ha
      exact h ((RESID319.labelledAllowed_project q J Y).mpr
        ((AFD08.allowed_configEquiv q J Y).mp ha))
  have hz : Thermal.Slab.labelledKernel g J r t (configEquiv J X) (configEquiv J Y) = 0 := by
    rcases hx with hx | hy
    · rw [F2SAN006.labelled_symmetry g J r t (by simp [g, SUPT.native, Thermal.Slab.physicalRegion])]
      exact F2SAN006.labelled_zero_right g J r t _ _ hx
    · exact F2SAN006.labelled_zero_right g J r t _ _ hy
  have hr : (Thermal.Slab.freeBridge g J t (configEquiv J X) (configEquiv J Y)).restrict
      (Thermal.Slab.survival g J r) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    simpa only [Measure.restrict_apply_univ, Thermal.Slab.labelledKernel] using hz
  change ((Thermal.Slab.fieldKernel g J r t W (configEquiv J X) (configEquiv J Y)).toReal : ℂ) = 0
  rw [Thermal.Slab.fieldKernel, hr, lintegral_zero_measure]
  simp

end SFLean.Full.W.RESID5.Path
