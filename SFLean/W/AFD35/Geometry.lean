module

public import SFLean.Full.Contrib.AFD.Penalty
public import SFLean.W.THW061.ColorEnergy
public import Mathlib.MeasureTheory.Group.AddCircle

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD35
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def distanceLip : NNReal := (3 : NNReal) ^ (1 / (2 : ℝ≥0∞)).toReal

theorem lipschitz_distance (g : Geometry) (v : Point) :
    LipschitzWith distanceLip (fun x => distance g x v) := by
  cases g with
  | container U =>
    have h := (LipschitzWith.dist_left (WithLp.toLp 2 v)).comp
      (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 3 => ℝ))
    simpa [Function.comp_def, distance, distanceLip, PiLp.dist_eq_of_L2, Real.dist_eq,
      sq_abs] using h
  | torus L =>
    have hp : LipschitzWith 1 (fun x : Point =>
        fun c : Fin 3 => (x c : AddCircle L.val)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [NNReal.coe_one, one_mul]
      apply (dist_pi_le_iff dist_nonneg).2
      intro c
      calc
        _ ≤ |x c - y c| := by
          rw [dist_eq_norm, ← AddCircle.coe_sub]
          exact QuotientAddGroup.norm_mk_le_norm
        _ ≤ dist x y := by simpa [Real.dist_eq] using dist_le_pi_dist x y c
    have h := (LipschitzWith.dist_left
      (WithLp.toLp 2 (fun c => (v c : AddCircle L.val)))).comp
      ((PiLp.lipschitzWith_toLp 2
        (fun _ : Fin 3 => AddCircle L.val)).comp hp)
    simpa [Function.comp_def, distance, distanceLip, PiLp.dist_eq_of_L2,
      OAI.HardSphere.torusDistance] using h

theorem distanceTo_attained (g : Geometry) (A : Finset Site) (hA : A.Nonempty)
    (x : Point) : ∃ v ∈ A, distanceTo g A x = distance g x (sitePoint v) := by
  obtain ⟨v, hv, hmin⟩ := A.exists_min_image (fun v => distance g x (sitePoint v)) hA
  refine ⟨v, hv, ?_⟩
  rw [distanceTo, ite_eq_right hA.ne_empty]
  exact (show IsLeast {d | ∃ w ∈ A, d = distance g x (sitePoint w)}
      (distance g x (sitePoint v)) from
    ⟨⟨v, hv, rfl⟩, by rintro d ⟨w, hw, rfl⟩; exact hmin w hw⟩).csInf_eq

theorem distanceTo_le (g : Geometry) (A : Finset Site) (hA : A.Nonempty)
    (x : Point) (v : Site) (hv : v ∈ A) :
    distanceTo g A x ≤ distance g x (sitePoint v) := by
  rw [distanceTo, ite_eq_right hA.ne_empty]
  have hb : BddBelow {d | ∃ w ∈ A, d = distance g x (sitePoint w)} :=
    ⟨0, by rintro d ⟨z, hz, rfl⟩; cases g <;> exact Real.sqrt_nonneg _⟩
  exact csInf_le hb ⟨v, hv, rfl⟩

theorem lipschitz_distanceTo (g : Geometry) (A : Finset Site) (hA : A.Nonempty) :
    LipschitzWith distanceLip (distanceTo g A) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, abs_sub_le_iff]
  have hb (x y : Point) : distanceTo g A x - distanceTo g A y ≤
      (distanceLip : ℝ) * dist x y := by
    obtain ⟨v, hv, he⟩ := distanceTo_attained g A hA y
    have hh := (lipschitz_distance g (sitePoint v)).dist_le_mul x y
    rw [Real.dist_eq] at hh
    have hh' := (abs_le.mp hh).2
    have hm := distanceTo_le g A hA x v hv
    rw [he]
    linarith
  exact ⟨hb x y, by simpa [dist_comm] using hb y x⟩

theorem distanceTo_translate (L : OAI.HardSphere.Length) (A : Finset Site)
    (z : Fin 3 → ℤ) (x : Point) :
    distanceTo (.torus L) A (fun c => x c + L.val*(z c : ℝ)) =
      distanceTo (.torus L) A x := by
  have hp : (fun c : Fin 3 => ((x c + L.val*(z c : ℝ) : ℝ) : AddCircle L.val)) =
      (fun c => (x c : AddCircle L.val)) := by
    funext c
    rw [AddCircle.coe_add, mul_comm L.val, ← zsmul_eq_mul,
      AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]
  have hd (v : Site) :
      distance (.torus L) (fun c => x c + L.val*(z c : ℝ)) (sitePoint v) =
        distance (.torus L) x (sitePoint v) := by
    exact congrArg (fun t => OAI.HardSphere.torusDistance L t
      (fun c => (sitePoint v c : AddCircle L.val))) hp
  simp only [distanceTo, hd]

end SFLean.Full.W.AFD35
