module

public import SFLean.Full.Contrib.AFD.Localization
public import OAI.Analysis.HardSphere.Geometry.CenteredCircleLift

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD33
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem distanceTo_le_site (g : Geometry) (A : Finset Site) (x : Point)
    {v : Site} (hv : v ∈ A) : distanceTo g A x ≤ distance g x (sitePoint v) := by
  unfold distanceTo
  rw [ite_eq_right (Finset.ne_empty_of_mem hv)]
  apply csInf_le
  · have he : {d | ∃ w ∈ A, d = distance g x (sitePoint w)} =
        (fun w => distance g x (sitePoint w)) '' (A : Set Site) := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
      aesop
    rw [he]
    exact (A.finite_toSet.image _).bddBelow
  · exact ⟨v, hv, rfl⟩

theorem torus_distanceTo_le_add (L : OAI.HardSphere.Length) (A : Finset Site)
    (hA : A.Nonempty) (x y : Point) :
    distanceTo (.torus L) A x ≤ distance (.torus L) x y + distanceTo (.torus L) A y := by
  have hh : distanceTo (.torus L) A x - distance (.torus L) x y ≤
      distanceTo (.torus L) A y := by
    unfold distanceTo
    rw [ite_eq_right hA.ne_empty, ite_eq_right hA.ne_empty]
    apply le_csInf
    · obtain ⟨v, hv⟩ := hA
      exact ⟨_, v, hv, rfl⟩
    · rintro d ⟨v, hv, rfl⟩
      have h₁ := distanceTo_le_site (.torus L) A x hv
      rw [distanceTo, ite_eq_right hA.ne_empty] at h₁
      have h₂ := OAI.HardSphere.torusDistance_triangle' L
        (fun c => (x c : AddCircle L.val)) (fun c => (y c : AddCircle L.val))
        (fun c => ((v c : ℝ) : AddCircle L.val))
      change distance (.torus L) x (sitePoint v) ≤
        distance (.torus L) x y + distance (.torus L) y (sitePoint v) at h₂
      linarith
  linarith

theorem torus_cellIndex_circle {K : ℕ} (L : OAI.HardSphere.Length)
    (hL : L.val = (K : ℝ)) (x : Point) (c : Fin 3) :
    (((cellIndex (.torus L) x c : ℤ) : ℝ) : AddCircle L.val) =
      ((⌊x c + 1/2⌋ : ℤ) : ℝ) := by
  change (((⌊x c + 1/2⌋ % ⌊L.val⌋ : ℤ) : ℝ) : AddCircle L.val) = _
  rw [hL, Int.floor_natCast, Int.emod_def, Int.cast_sub, Int.cast_mul]
  rw [AddCircle.coe_sub]
  have hz : (((K : ℤ) : ℝ) : AddCircle L.val) = 0 := by
    simpa only [Int.cast_natCast, ← hL] using AddCircle.coe_period L.val
  have he : (((K : ℤ) : ℝ) * ((⌊x c + 1/2⌋ / (K : ℤ) : ℤ) : ℝ) : AddCircle L.val) = 0 := by
    rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul, hz, zsmul_zero]
  rw [hL] at he
  rw [he, sub_zero]

theorem torus_distance_cellIndex_le_one {K : ℕ} (L : OAI.HardSphere.Length)
    (hL : L.val = (K : ℝ)) (x : Point) :
    distance (.torus L) x (sitePoint (cellIndex (.torus L) x)) ≤ 1 := by
  unfold distance OAI.HardSphere.torusDistance
  apply Real.sqrt_le_one.mpr
  calc
    _ ≤ ∑ _c : Fin 3, (1/4 : ℝ) := by
      apply Finset.sum_le_sum
      intro c _
      change dist (x c : AddCircle L.val)
        (((cellIndex (.torus L) x c : ℤ) : ℝ) : AddCircle L.val) ^ 2 ≤ _
      rw [torus_cellIndex_circle L hL x c, dist_eq_norm, ← AddCircle.coe_sub]
      have hn := QuotientAddGroup.norm_mk_le_norm
        (S := AddSubgroup.zmultiples L.val) (m := x c - (⌊x c + 1/2⌋ : ℤ))
      have hlow := Int.floor_le (x c + 1/2)
      have hupp := Int.lt_floor_add_one (x c + 1/2)
      have hb : ‖x c - (⌊x c + 1/2⌋ : ℤ)‖ ≤ (1/2 : ℝ) := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have hc := hn.trans hb
      nlinarith [norm_nonneg ((x c - (⌊x c + 1/2⌋ : ℤ) : ℝ) : AddCircle L.val)]
    _ ≤ 1 := by norm_num

theorem shell_inside_eq_one_of_cell (q : Contrib.SUPT.Job) (A : Finset Site)
    (hA : A.Nonempty) (h Cmask : ℝ) (O : Set Point) (m : Masks)
    (hm : Fix2.THM1.ShellMaskBoundsStatementV2 (Contrib.AFD.energy q).geometry
      A h Cmask O m) (x : Point)
    (hx : distanceTo (Contrib.AFD.energy q).geometry A
      (sitePoint (cellIndex (Contrib.AFD.energy q).geometry x)) + 1 ≤ h) :
    m.inside x = 1 := by
  apply hm.2.2.2.1
  have htri := torus_distanceTo_le_add (Contrib.SUPT.length q) A hA x
    (sitePoint (cellIndex (Contrib.AFD.energy q).geometry x))
  have hcell := torus_distance_cellIndex_le_one (Contrib.SUPT.length q)
    (K := q.K.val) rfl x
  change distanceTo (Contrib.AFD.energy q).geometry A x ≤ _ at htri
  dsimp [Contrib.AFD.energy] at hx htri ⊢
  linarith

end SFLean.Full.W.AFD33
