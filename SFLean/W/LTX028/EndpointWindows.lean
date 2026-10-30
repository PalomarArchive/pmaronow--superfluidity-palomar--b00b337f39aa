module

public import SFLean.Full.Torus.InsertionNodes
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace SFLean.Full.W.LTX028

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem torusDistance_eq_dist (L : Length) (x y : Torus L) :
    torusDistance L x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) :=
  (PiLp.dist_eq_of_L2 _ _).symm

theorem torusDistance_triangle (L : Length) (x y z : Torus L) :
    torusDistance L x z ≤ torusDistance L x y + torusDistance L y z := by
  simp only [torusDistance_eq_dist]
  exact dist_triangle _ _ _

theorem torusDistance_project_le (L : Length) (x y : R3) :
    torusDistance L (project L x) (project L y) ≤ ‖x-y‖ := by
  rw [torusDistance, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro c _
  change dist (x c : AddCircle L.val) (y c : AddCircle L.val) ^ 2 ≤ ‖x c-y c‖ ^ 2
  apply (sq_le_sq₀ dist_nonneg (norm_nonneg _)).mpr
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem project_lift (p : SlabParams) (ω : RowPath p) (s : Time) :
    project (side p) (lift p ω s) = ω s := by
  funext c
  exact Classical.epsilon_spec (lift_exists (side p) ω) s c

theorem torusDistance_le_lift (p : SlabParams) (ω : RowPath p) (s u : Time) :
    torusDistance (side p) (ω s) (ω u) ≤ ‖lift p ω s-lift p ω u‖ := by
  rw [← project_lift p ω s, ← project_lift p ω u]
  exact torusDistance_project_le (side p) _ _

theorem norm_sub_le_diameterOn (p : SlabParams) (ω : RowPath p) (A : Set Time)
    {s u : Time} (hs : s ∈ A) (hu : u ∈ A) :
    ‖lift p ω s-lift p ω u‖ ≤ diameterOn p ω A := by
  apply le_csSup
  · refine ⟨2*‖lift p ω‖, ?_⟩
    rintro d ⟨a, _, b, _, rfl⟩
    have ha := (lift p ω).norm_coe_le_norm a
    have hb := (lift p ω).norm_coe_le_norm b
    have ht := norm_sub_le (lift p ω a) (lift p ω b)
    linarith
  · exact ⟨s, hs, u, hu, rfl⟩

theorem window_separation (p : SlabParams) (ω η : RowPath p) (A : Set Time)
    {u s : Time} (hu : u ∈ A) (hs : s ∈ A)
    (hsep : s0 p < torusDistance (side p) (ω u) (η u))
    (hω : diameterOn p ω A ≤ s0 p/8) (hη : diameterOn p η A ≤ s0 p/8)
    (hr : r p < 3*s0 p/4) :
    r p < torusDistance (side p) (ω s) (η s) := by
  have hω' := ((torusDistance_le_lift p ω u s).trans
    (norm_sub_le_diameterOn p ω A hu hs)).trans hω
  have hη' := ((torusDistance_le_lift p η s u).trans
    (norm_sub_le_diameterOn p η A hs hu)).trans hη
  have hfirst := torusDistance_triangle (side p) (ω u) (ω s) (η u)
  have hsecond := torusDistance_triangle (side p) (ω s) (η s) (η u)
  linarith

theorem EndpointWindowsStatement_holds : SFLean.Full.Torus.EndpointWindowsStatement := by
  intro p hp E hE i hi j hj k _ hki l _ hlj η hη ω hω
  obtain ⟨_, _, _, hD, _, _, _, hscales, _, _⟩ := hp
  have hDpos : 0 < D p := by linarith
  have hcut : 0 ≤ (D p)⁻¹/(2*p.t.val) :=
    div_nonneg (inv_nonneg.mpr hDpos.le) (mul_pos (by norm_num) p.t.property).le
  have hzero : zeroTime ∈ firstWindow p := hcut
  have hone : oneTime ∈ lastWindow p := by
    change 1-(D p)⁻¹/(2*p.t.val) ≤ 1
    linarith
  have hr : r p < 3*s0 p/4 := hscales.2.2.2.2.2.1
  obtain ⟨hηm, hηp, _⟩ := hη
  obtain ⟨hωm, hωp⟩ := hω
  rintro ⟨s, hs, hcollision⟩
  rcases hs with hs | hs
  · have hsep : s0 p < torusDistance (side p) (ω zeroTime) (η zeroTime) := by
      rw [hωm.1, hηm.1]
      exact hE.1 i hi k hki
    exact (not_lt_of_ge hcollision)
      (window_separation p ω η (firstWindow p) hzero hs hsep
        hωm.2.2.2.2 hηm.2.2.2.2 hr)
  · have hsep : s0 p < torusDistance (side p) (ω oneTime) (η oneTime) := by
      rw [hωp.1, hηp.1]
      exact hE.2 j hj l hlj
    exact (not_lt_of_ge hcollision)
      (window_separation p ω η (lastWindow p) hone hs hsep
        hωp.2.2.2.2 hηp.2.2.2.2 hr)

end SFLean.Full.W.LTX028
