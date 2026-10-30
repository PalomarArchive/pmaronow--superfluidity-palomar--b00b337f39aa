module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

noncomputable section

open SFLean.Full.NCRI SFLean.Full.NCRI.Local
open scoped Classical

namespace SFLean.Full.W.LNX043

theorem permitted_coordinate_bound (p : Parameters) (E : Exposed p)
    (hE : validTables p E) (i : Row p) (hi : i ∈ rows p E)
    (j : Row p) (w : Path) (hw : w ∈ permitted p E i j)
    (s : Time) (c : Fin 3) :
    |w s c - (anchor p E i c : ℝ)| ≤ 61 := by
  have hpath := (half_range p _ _ w hw.1 hw.2.1).2 s
  have hcoord : |w s c - w 0 c| ≤ 60 := by
    have hc := PiLp.norm_apply_le (w s - w 0) c
    change |w s c - w 0 c| ≤ ‖w s - w 0‖ at hc
    exact hc.trans hpath
  have hcell := (hE.2.2 i hi).1 c
  rw [← hw.1.1] at hcell
  have hsum := abs_add_le (w s c - w 0 c) (w 0 c - (anchor p E i c : ℝ))
  rw [sub_add_sub_cancel] at hsum
  have hzero : |w 0 c - (anchor p E i c : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hcell.1], by linarith [hcell.2]⟩
  linarith

theorem cellDistance_le_of_coordinate_bounds (v u : Cell)
    (h : ∀ c, |(v c : ℝ) - (u c : ℝ)| ≤ 123) : cellDistance v u ≤ 123 := by
  apply Finset.sup_le
  intro c _
  have hc : ((v c - u c).natAbs : ℝ) ≤ 123 := by
    simpa only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] using h c
  exact_mod_cast hc

theorem DistantAvoidanceStatement_holds :
    SFLean.Full.NCRI.Local.DistantAvoidanceStatement := by
  intro p hp E hE i hi k hk hfar j _ l _ w hw z hz s
  by_contra hnot
  have hnear : dist (w s) (z s) ≤ r p := le_of_not_gt hnot
  rcases hp with ⟨_, _, _, _, _, _, _, _, hscale, _, _⟩
  have hr : r p < 1 / 32 := hscale.2.2.2.2.2.2.2
  have hcells : cellDistance (anchor p E i) (anchor p E k) ≤ 123 := by
    apply cellDistance_le_of_coordinate_bounds
    intro c
    have hi' := abs_le.mp (permitted_coordinate_bound p E hE i hi j w hw s c)
    have hk' := abs_le.mp (permitted_coordinate_bound p E hE k hk l z hz s c)
    have hc : |w s c - z s c| ≤ r p := by
      have hc' := PiLp.dist_apply_le (w s) (z s) c
      rw [Real.dist_eq] at hc'
      exact hc'.trans hnear
    obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
    apply abs_le.mpr
    constructor <;> linarith [hi'.1, hi'.2, hk'.1, hk'.2]
  omega

end SFLean.Full.W.LNX043
