module

public import SFLean.Full.Torus.DilationNodes
public import SFLean.W.RTW087.HomologyLength
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace SFLean.Full.W.LTX002

open SFLean.Full.Torus SFLean.Full.Defs.Paths
open Set
open scoped Classical

theorem nearestLift_coordinate (p : SlabParams) (center : R3)
    (x : Torus (side p)) (c : Fin 3) (u : ℝ)
    (hu : u ∈ Ico (-((side p).val/2)) (-((side p).val/2)+(side p).val))
    (hx : x c-(center c : AddCircle (side p).val) = (u : AddCircle (side p).val)) :
    nearestLift p center x c = center c+u := by
  change center c +
    (QuotientAddGroup.equivIcoMod (side p).property (-((side p).val/2))
      (x c-(center c : AddCircle (side p).val))).val = center c+u
  rw [hx]
  congr 1
  exact congrArg Subtype.val
    ((QuotientAddGroup.equivIcoMod (side p).property (-((side p).val/2))).right_inv ⟨u,hu⟩)

theorem nearestLift_sub_coe (p : SlabParams) (center : R3)
    (x : Torus (side p)) (c : Fin 3) :
    ((nearestLift p center x c-center c : ℝ) : AddCircle (side p).val) =
      x c-(center c : AddCircle (side p).val) := by
  change ((center c +
    (QuotientAddGroup.equivIcoMod (side p).property (-((side p).val/2))
      (x c-(center c : AddCircle (side p).val))).val-center c : ℝ) :
      AddCircle (side p).val) = _
  rw [add_sub_cancel_left]
  exact (QuotientAddGroup.equivIcoMod (side p).property (-((side p).val/2))).left_inv _

theorem inCell_nearestLift_bound (p : SlabParams) (hK : 2000 ≤ p.K.val)
    (v : Cell p) (x : Torus (side p)) (hx : inCell p v x) (c : Fin 3) :
    |nearestLift p (cellCenter p v) x c-cellCenter p v c| ≤ 1 := by
  obtain ⟨u, hu, hxu⟩ := hx c
  have hKr : (2000 : ℝ) ≤ (side p).val := by
    change (2000 : ℝ) ≤ (p.K.val : ℝ)
    exact_mod_cast hK
  have huc : u ∈ Ico (-((side p).val/2)) (-((side p).val/2)+(side p).val) := by
    constructor <;> linarith [hu.1, hu.2]
  have hxe : x c-((cellCenter p v c : ℝ) : AddCircle (side p).val) =
      (u : AddCircle (side p).val) := by
    rw [hxu]
    change (((v c).val+u : ℝ) : AddCircle (side p).val) -
      (((v c).val : ℝ) : AddCircle (side p).val) = _
    rw [AddCircle.coe_add, add_sub_cancel_left]
  rw [nearestLift_coordinate p _ x c u huc hxe, add_sub_cancel_left]
  exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩

theorem permitted_terminal_bound (hl : LocalEndpointDisplacementStatement)
    (hc : LocalChartStatement) (p : SlabParams) (hs : standing p)
    (E : Exposed p) (hE : ValidTables p E) (i : Row p) (hi : i ∈ rows p E)
    (j : Row p) (hj : j ∈ slots p E) (ω : RowPath p)
    (hω : ω ∈ permitted p E i j) (c : Fin 3) :
    |nearestLift p (cellCenter p (anchor p E i)) (E.1.2 j) c-
      cellCenter p (anchor p E i) c| ≤ 41 := by
  have hy := inCell_nearestLift_bound p hs.2.2.1 _ _ (hE.2.2 i hi) c
  have hd : |displacement (side p) ω c| ≤ 40 := by
    have hb : |displacement (side p) ω c| ≤ ‖displacement (side p) ω‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (displacement (side p) ω) c
    exact hb.trans (half_range p _ _ ω hω.1 hω.2.1).1
  have he := congrArg (fun v : R3 => v c) (hl hc p hs E hE i hi j hj ω hω)
  change displacement (side p) ω c =
    nearestLift p (cellCenter p (anchor p E i)) (E.1.2 j) c-
    nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i) c at he
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem circle_eq_of_zmod_eq (K : ℕ) (a b : ℤ)
    (h : (a : ZMod K) = (b : ZMod K)) :
    ((a : ℝ) : AddCircle (K : ℝ)) = ((b : ℝ) : AddCircle (K : ℝ)) := by
  have hd : (K : ℤ) ∣ a-b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).mp (by
    rw [Int.cast_sub, h, sub_self])
  obtain ⟨m,hm⟩ := hd
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, ← Int.cast_sub]
  apply (AddCircle.coe_eq_zero_iff (K : ℝ)).mpr
  refine ⟨m, ?_⟩
  rw [zsmul_eq_mul, hm, Int.cast_mul, Int.cast_natCast]
  ring

theorem stepDelta_circle (p : SlabParams) (v w : Cell p)
    (hf : SFLean.Full.Routes.face (routeCell p v) (routeCell p w)) (c : Fin 3) :
    ((SFLean.Full.Routes.intCoord
      (SFLean.Full.Routes.stepDelta (routeCell p v) (routeCell p w)) c : ℝ) :
        AddCircle (side p).val) =
      ((cellCenter p w c-cellCenter p v c : ℝ) : AddCircle (side p).val) := by
  have he := SFLean.Full.W.RTW087.stepDelta_cast (by exact p.K.property.ne')
    (routeCell p v) (routeCell p w) hf c
  have he' : (SFLean.Full.Routes.intCoord
      (SFLean.Full.Routes.stepDelta (routeCell p v) (routeCell p w)) c : ZMod p.K.val) =
        (((w c).val : ℤ)-((v c).val : ℤ) : ℤ) := by
    simpa [routeCell] using he
  simpa [Int.cast_sub, cellCenter, side] using circle_eq_of_zmod_eq p.K.val _ _ he'

theorem neighboring_representatives (p : SlabParams) (hK : 2000 ≤ p.K.val)
    (v w : Cell p) (hf : SFLean.Full.Routes.face (routeCell p v) (routeCell p w))
    (x : Torus (side p)) (c : Fin 3)
    (hv : |nearestLift p (cellCenter p v) x c-cellCenter p v c| ≤ 41)
    (hw : |nearestLift p (cellCenter p w) x c-cellCenter p w c| ≤ 41) :
    nearestLift p (cellCenter p v) x c-cellCenter p v c =
      (SFLean.Full.Routes.intCoord
        (SFLean.Full.Routes.stepDelta (routeCell p v) (routeCell p w)) c : ℝ) +
      (nearestLift p (cellCenter p w) x c-cellCenter p w c) := by
  let d := SFLean.Full.Routes.intCoord
    (SFLean.Full.Routes.stepDelta (routeCell p v) (routeCell p w)) c
  have hd : |(d : ℝ)| ≤ 1 := by
    have hh := SFLean.Full.W.RTW087.stepDelta_natAbs_le_one
      (by omega : p.K.val ≠ 0) (routeCell p v) (routeCell p w) c
    have hh' : |d| ≤ (1 : ℤ) := by
      simpa only [Int.natCast_natAbs, Nat.cast_one] using (Int.ofNat_le.mpr hh)
    exact_mod_cast hh'
  have hKr : (2000 : ℝ) ≤ (side p).val := by
    change (2000 : ℝ) ≤ (p.K.val : ℝ)
    exact_mod_cast hK
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (a := -((side p).val/2)) (p := (side p).val) ?_ ?_).mp
  · rw [AddCircle.coe_add, nearestLift_sub_coe, nearestLift_sub_coe,
      stepDelta_circle p v w hf c, AddCircle.coe_sub]
    abel
  · constructor <;> linarith [(abs_le.mp hv).1, (abs_le.mp hv).2]
  · constructor <;> linarith [(abs_le.mp hw).1, (abs_le.mp hw).2,
      (abs_le.mp hd).1, (abs_le.mp hd).2]

end SFLean.Full.W.LTX002
