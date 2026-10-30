module

public import SFLean.Full.Contrib.ACAL.Profiles
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.ACAL25
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem coordinateDistance_nonneg (g : Geometry) (x y : Point) (c : Fin 3) :
    0 ≤ coordinateDistance g x y c := by
  cases g <;> simp [coordinateDistance, dist_nonneg]

theorem coordinateDistance_lift (L : OAI.HardSphere.Length) (x z : ℝ) :
    dist (x : AddCircle L.val) (z : AddCircle L.val) =
      |x-z-(round (L.val⁻¹*(x-z)) : ℝ)*L.val| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]

theorem cellIndex_of_central (g : Geometry) (hg : geometryValid g)
    (v : Site) (hv : siteValid g v) (x : Point)
    (hx : ∀ c, coordinateDistance g x (sitePoint v) c < 1/2) :
    cellIndex g x = v := by
  cases g with
  | container U =>
    funext c
    change ⌊x c + 1/2⌋ = v c
    have h := abs_lt.mp (hx c)
    apply Int.floor_eq_iff.mpr
    constructor <;> dsimp [coordinateDistance, sitePoint] at h <;> linarith
  | torus L =>
    obtain ⟨K, hK, he⟩ := hg.1
    funext c
    let n : ℤ := round (L.val⁻¹*(x c-(v c : ℝ)))
    have ht : |x c-(v c : ℝ)-(n : ℝ)*L.val| < 1/2 := by
      simpa only [coordinateDistance, sitePoint, coordinateDistance_lift, n] using hx c
    have hf : ⌊x c+1/2⌋ = v c+n*(K : ℤ) := by
      apply Int.floor_eq_iff.mpr
      have hh := abs_lt.mp ht
      push_cast
      rw [he] at hh
      constructor <;> linarith
    change ⌊x c+1/2⌋ % ⌊L.val⌋ = v c
    rw [hf, he]
    simp only [Int.floor_natCast]
    rw [Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (hv c).1 (by exact_mod_cast (hv c).2.trans_eq he)

theorem central_site_unique (g : Geometry) (hg : geometryValid g)
    (v w : Site) (hv : siteValid g v) (hw : siteValid g w) (x : Point)
    (hxv : ∀ c, coordinateDistance g x (sitePoint v) c < 1/2)
    (hxw : ∀ c, coordinateDistance g x (sitePoint w) c < 1/2) : v = w :=
  (cellIndex_of_central g hg v hv x hxv).symm.trans
    (cellIndex_of_central g hg w hw x hxw)

theorem coordinateDistance_lipschitz (g : Geometry) (v : Site) (c : Fin 3) :
    LipschitzWith 1 (fun x : Point => coordinateDistance g x (sitePoint v) c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  cases g with
  | container U =>
    change dist |x c-(v c : ℝ)| |y c-(v c : ℝ)| ≤ dist x y
    calc
      _ ≤ dist (x c-(v c : ℝ)) (y c-(v c : ℝ)) := by
        simpa only [Real.dist_eq] using
          (abs_abs_sub_abs_le_abs_sub (x c-(v c : ℝ)) (y c-(v c : ℝ)))
      _ = dist (x c) (y c) := dist_sub_right _ _ _
      _ ≤ dist x y := dist_le_pi_dist x y c
  | torus L =>
    change dist (dist (x c : AddCircle L.val) _) (dist (y c : AddCircle L.val) _) ≤ _
    calc
      _ ≤ dist (x c : AddCircle L.val) (y c : AddCircle L.val) :=
        dist_dist_dist_le_left _ _ _
      _ = ‖((x c-y c : ℝ) : AddCircle L.val)‖ := by
        rw [dist_eq_norm, ← AddCircle.coe_sub]
      _ ≤ ‖x c-y c‖ := QuotientAddGroup.norm_mk_le_norm
      _ = dist (x c) (y c) := (dist_eq_norm _ _).symm
      _ ≤ dist x y := dist_le_pi_dist x y c

theorem coordinateDistance_periodic (L : OAI.HardSphere.Length)
    (x : Point) (z : Fin 3 → ℤ) (v : Site) (c : Fin 3) :
    coordinateDistance (.torus L) (fun c => x c+L.val*(z c : ℝ)) (sitePoint v) c =
      coordinateDistance (.torus L) x (sitePoint v) c := by
  simp [coordinateDistance, mul_comm L.val, ← zsmul_eq_mul]

def siteRadius (g : Geometry) (v : Site) (x : Point) : ℝ :=
  ‖fun c => coordinateDistance g x (sitePoint v) c‖

theorem siteRadius_lipschitz (g : Geometry) (v : Site) :
    LipschitzWith 1 (siteRadius g v) := by
  have hp : LipschitzWith 1 (fun x : Point =>
      fun c => coordinateDistance g x (sitePoint v) c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro c
    simpa only [NNReal.coe_one, one_mul] using
      (coordinateDistance_lipschitz g v c).dist_le_mul x y
  change LipschitzWith 1 (fun x : Point => ‖fun c => coordinateDistance g x (sitePoint v) c‖)
  simpa only [one_mul, Function.comp_def] using lipschitzWith_one_norm.comp hp

theorem coordinateDistance_le_siteRadius (g : Geometry) (v : Site) (x : Point)
    (c : Fin 3) : coordinateDistance g x (sitePoint v) c ≤ siteRadius g v x := by
  calc
    _ = ‖coordinateDistance g x (sitePoint v) c‖ :=
      (Real.norm_of_nonneg (coordinateDistance_nonneg g x _ c)).symm
    _ ≤ _ := norm_le_pi_norm _ c

theorem siteRadius_le_iff (g : Geometry) (v : Site) (x : Point) {r : ℝ} (hr : 0 ≤ r) :
    siteRadius g v x ≤ r ↔ ∀ c, coordinateDistance g x (sitePoint v) c ≤ r := by
  simp only [siteRadius, pi_norm_le_iff_of_nonneg hr,
    Real.norm_of_nonneg (coordinateDistance_nonneg g x _ _)]

end SFLean.Full.W.ACAL25
