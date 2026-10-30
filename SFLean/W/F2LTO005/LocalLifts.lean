module

public import SFLean.Full.Fix2.LTOR.MassNodes
public import SFLean.W.PATH010.Representative

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO005
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem project_nearestLift (p : SlabParams) (c : R3) (x : Torus (side p)) :
    project (side p) (nearestLift p c x) = x := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  funext j
  change ((c j + ((QuotientAddGroup.equivIcoMod (side p).property
    (-((side p).val/2))) (x j-(c j : AddCircle (side p).val))).val : ℝ) :
      AddCircle (side p).val) = x j
  rw [AddCircle.coe_add]
  have h : (((QuotientAddGroup.equivIcoMod (side p).property (-((side p).val/2))
      (x j-(c j : AddCircle (side p).val))).val : ℝ) : AddCircle (side p).val) =
        x j-(c j : AddCircle (side p).val) := AddCircle.coe_equivIco
  rw [h, add_sub_cancel]

theorem nearestLift_eq_of_bounds (p : SlabParams) (c z : R3)
    (h : ∀ j, z j-c j ∈ Ico (-((side p).val/2)) ((side p).val/2)) :
    nearestLift p c (project (side p) z) = z := by
  ext j
  change c j + ((QuotientAddGroup.equivIcoMod (side p).property (-((side p).val/2)))
    ((z j : AddCircle (side p).val)-(c j : AddCircle (side p).val))).val = z j
  rw [← AddCircle.coe_sub, QuotientAddGroup.equivIcoMod_coe]
  dsimp
  have hm : toIcoMod (side p).property (-((side p).val/2)) (z j-c j) = z j-c j :=
    (toIcoMod_eq_self _).mpr ⟨(h j).1, by linarith [(h j).2]⟩
  rw [hm]
  ring

theorem nearestLift_eq_of_near (p : SlabParams) (hs : standing p) (c z : R3)
    (h : ‖z-c‖ ≤ 20) : nearestLift p c (project (side p) z) = z := by
  apply nearestLift_eq_of_bounds
  intro j
  have hc : |z j-c j| ≤ 20 := (PiLp.norm_apply_le (z-c) j).trans h
  have hK : (2000 : ℝ) ≤ (side p).val := by
    change (2000 : ℝ) ≤ (p.K.val : ℝ)
    exact_mod_cast hs.2.2.1
  exact ⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩

theorem nearestLift_cell_bound (p : SlabParams) (hs : standing p) (v : Cell p)
    (x : Torus (side p)) (hx : inCell p v x) :
    ‖nearestLift p (cellCenter p v) x-cellCenter p v‖ ≤ 1 := by
  choose u hu he using hx
  let z : R3 := cellCenter p v + WithLp.toLp 2 u
  have hz : project (side p) z = x := by
    funext j
    exact (he j).symm
  have hb : nearestLift p (cellCenter p v) x = z := by
    rw [← hz]
    apply nearestLift_eq_of_bounds
    intro j
    have hK : (2000 : ℝ) ≤ (side p).val := by
      change (2000 : ℝ) ≤ (p.K.val : ℝ)
      exact_mod_cast hs.2.2.1
    change cellCenter p v j + u j-cellCenter p v j ∈ _
    exact ⟨by linarith [(hu j).1], by linarith [(hu j).2]⟩
  rw [hb]
  have hsq (j : Fin 3) : u j ^ 2 ≤ (1/4 : ℝ) := by
    nlinarith [(hu j).1, (hu j).2]
  have hn : ‖z-cellCenter p v‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [z, add_sub_cancel_left,
      Fin.sum_univ_three]
    linarith [hsq 0, hsq 1, hsq 2]
  nlinarith [norm_nonneg (z-cellCenter p v)]

theorem liftedEndpoint_injective (L : Length) (Z : Start 1) :
    Function.Injective (liftedEndpoint 1 L Z) := by
  intro k l h
  funext i j
  have he := congrArg (fun X : Start 1 => X i j) h
  change Z i j + L.val*(k i j : ℝ) = Z i j + L.val*(l i j : ℝ) at he
  have hr : (k i j : ℝ) = (l i j : ℝ) := by nlinarith [L.property]
  exact_mod_cast hr

theorem tsum_nearest_lift (p : SlabParams) (hs : standing p) (Z : Start 1) (u : R3)
    (f : R3 → ℝ≥0∞) (hf : ∀ z, ¬ ‖z-u‖ ≤ 20 → f z = 0) :
    (∑' k : Sector 1, f (liftedEndpoint 1 (side p) Z k 0)) =
      f (nearestLift p u (project (side p) (Z 0))) := by
  have hproj (k : Sector 1) : project (side p) (liftedEndpoint 1 (side p) Z k 0) =
      project (side p) (Z 0) := by
    funext j
    exact SFLean.Full.W.PATH010.coe_lattice_shift (side p) (Z 0 j) (k 0 j)
  have hrep : projectConfiguration 1 (side p) Z = projectConfiguration 1 (side p)
      (fun _ => nearestLift p u (project (side p) (Z 0))) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact (project_nearestLift p u _).symm
  obtain ⟨k0, hk0⟩ := SFLean.Full.W.PATH010.exists_lattice_shift 1 (side p) Z
    (fun _ => nearestLift p u (project (side p) (Z 0))) hrep
  have hk0v : liftedEndpoint 1 (side p) Z k0 0 =
      nearestLift p u (project (side p) (Z 0)) := (congrFun hk0 0).symm
  rw [tsum_eq_single k0, hk0v]
  intro k hk
  by_cases hnear : ‖liftedEndpoint 1 (side p) Z k 0-u‖ ≤ 20
  · have heq := nearestLift_eq_of_near p hs u (liftedEndpoint 1 (side p) Z k 0) hnear
    rw [hproj k] at heq
    have he : liftedEndpoint 1 (side p) Z k = liftedEndpoint 1 (side p) Z k0 := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact heq.symm.trans hk0v.symm
    exact (hk (liftedEndpoint_injective (side p) Z he)).elim
  · exact hf _ hnear

end SFLean.Full.W.F2LTO005
