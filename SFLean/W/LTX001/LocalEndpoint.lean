module

public import SFLean.Full.Torus.DilationNodes
public import SFLean.Full.Defs.Paths.LiftNodes

@[expose] public section

noncomputable section

open Set
open SFLean.Full.Defs.Paths SFLean.Full.Torus

namespace SFLean.Full.W.LTX001

lemma nearestLift_coordinate (p : SlabParams) (center : R3)
    (x : Torus (side p)) (c : Fin 3) (u : ℝ)
    (hu : u ∈ Ico (-((side p).val / 2))
      (-((side p).val / 2) + (side p).val))
    (hx : x c - (center c : AddCircle (side p).val) =
      (u : AddCircle (side p).val)) :
    nearestLift p center x c = center c + u := by
  change center c +
    (QuotientAddGroup.equivIcoMod (side p).property (-((side p).val / 2))
      (x c - (center c : AddCircle (side p).val))).val = center c + u
  rw [hx, QuotientAddGroup.equivIcoMod_coe]
  simp only [(toIcoMod_eq_self (side p).property).mpr hu]

lemma endpoint_displacement_of_half_tests (p : SlabParams) (hK : 2000 ≤ p.K.val)
    (v : Cell p) (y z : Torus (side p)) (ω : RowPath p)
    (hy : inCell p v y) (hm : halfMinus p y ω) (hp : halfPlus p z ω) :
    displacement (side p) ω =
      nearestLift p (cellCenter p v) z - nearestLift p (cellCenter p v) y := by
  have hside : (2000 : ℝ) ≤ (side p).val := by
    change (2000 : ℝ) ≤ (p.K.val : ℝ)
    exact_mod_cast hK
  have hnorm : ‖displacement (side p) ω‖ ≤ 40 := (half_range p y z ω hm hp).1
  have hlift : isLift (side p) ω (lift p ω) :=
    Classical.epsilon_spec (lift_exists (side p) ω)
  ext c
  obtain ⟨u, hu, hyu⟩ := hy c
  have hcoord : |displacement (side p) ω c| ≤ 40 := by
    have h := PiLp.norm_apply_le (displacement (side p) ω) c
    rw [Real.norm_eq_abs] at h
    exact h.trans hnorm
  have huI : u ∈ Ico (-((side p).val / 2))
      (-((side p).val / 2) + (side p).val) := by
    constructor <;> linarith [hu.1, hu.2]
  have hzI : u + displacement (side p) ω c ∈ Ico (-((side p).val / 2))
      (-((side p).val / 2) + (side p).val) := by
    constructor <;> linarith [(abs_le.mp hcoord).1, (abs_le.mp hcoord).2, hu.1, hu.2]
  have hstart : y c - (cellCenter p v c : AddCircle (side p).val) =
      (u : AddCircle (side p).val) := by
    rw [hyu, AddCircle.coe_add]
    change ((cellCenter p v c : AddCircle (side p).val) + ↑u) - ↑(cellCenter p v c) = ↑u
    abel
  have hproject : (displacement (side p) ω c : AddCircle (side p).val) =
      z c - y c := by
    change ((lift p ω oneTime c - lift p ω zeroTime c : ℝ) :
      AddCircle (side p).val) = z c - y c
    rw [AddCircle.coe_sub, hlift oneTime c, hlift zeroTime c, hm.1, hp.1]
  have hend : z c - (cellCenter p v c : AddCircle (side p).val) =
      ((u + displacement (side p) ω c : ℝ) : AddCircle (side p).val) := by
    rw [AddCircle.coe_add, hproject, ← hstart]
    abel
  have hstartLift := nearestLift_coordinate p (cellCenter p v) y c u huI hstart
  have hendLift := nearestLift_coordinate p (cellCenter p v) z c
    (u + displacement (side p) ω c) hzI hend
  change displacement (side p) ω c =
    nearestLift p (cellCenter p v) z c - nearestLift p (cellCenter p v) y c
  rw [hstartLift, hendLift]
  ring

theorem LocalEndpointDisplacementStatement_holds :
    SFLean.Full.Torus.LocalEndpointDisplacementStatement := by
  intro _ p hstanding E htables i hi j _ ω hω
  exact endpoint_displacement_of_half_tests p hstanding.2.2.1 (anchor p E i)
    (E.1.1 i) (E.1.2 j) ω (htables.2.2 i hi) hω.1 hω.2.1

end SFLean.Full.W.LTX001
