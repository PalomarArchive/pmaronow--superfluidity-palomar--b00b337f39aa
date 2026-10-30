module

public import SFLean.Full.Contrib.ACAL.Profiles
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

noncomputable section
open Set
open scoped Topology

namespace SFLean.Full.W.ACAL26
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

lemma integer_circle_close {K : ℕ} (hK : 0 < K) {a b : ℤ}
    (ha : 0 ≤ a ∧ (a : ℝ) < K) (hb : 0 ≤ b ∧ (b : ℝ) < K)
    (h : dist ((a : ℝ) : AddCircle (K : ℝ)) ((b : ℝ) : AddCircle (K : ℝ)) < 1) : a = b := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at h
  let n : ℤ := round ((K : ℝ)⁻¹ * ((a : ℝ) - b))
  have hd : |((a - b - n * (K : ℤ) : ℤ) : ℝ)| < 1 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using h
  have hd' : |a - b - n * (K : ℤ)| < 1 := by exact_mod_cast hd
  have he : a - b - n * (K : ℤ) = 0 := by
    have := abs_lt.mp hd'
    omega
  have hn : n = 0 := by
    have hk : (0 : ℝ) < K := by exact_mod_cast hK
    have he' : (a : ℝ) - b = (n : ℝ) * K := by exact_mod_cast (sub_eq_zero.mp he)
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha.1
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb.1
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · have hn0 : n ≤ -1 := by omega
      have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast hn0
      nlinarith [ha.2, hb.2]
    · have hn0 : 1 ≤ n := by omega
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith [ha.2, hb.2]
  simp [hn] at he
  exact sub_eq_zero.mp he

lemma central_singletons_disjoint (g : Geometry) (hg : geometryValid g)
    {u v : Site} (hu : siteValid g u) (hv : siteValid g v) (hne : u ≠ v) :
    Disjoint (centralRegion g {u} (1/8)) (centralRegion g {v} (1/8)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
  have hau : a = u := Finset.mem_singleton.mp ha
  have hbv : b = v := Finset.mem_singleton.mp hb
  subst a
  subst b
  apply hne
  funext c
  cases g with
  | container U =>
    have h1 := hax c
    have h2 := hbx c
    simp only [coordinateDistance, sitePoint] at h1 h2
    have h : |((u c - v c : ℤ) : ℝ)| < 1 := by
      rw [Int.cast_sub]
      calc
        |(u c : ℝ) - v c| ≤ |x c - u c| + |x c - v c| := by
          simpa [abs_sub_comm] using abs_sub_le (u c : ℝ) (x c) (v c : ℝ)
        _ < 1 := by linarith
    have h' : |u c - v c| < 1 := by exact_mod_cast h
    have he : u c - v c = 0 := by
      have := abs_lt.mp h'
      omega
    exact sub_eq_zero.mp he
  | torus L =>
    obtain ⟨K, hK, hL⟩ := hg.1
    have h1 := hax c
    have h2 := hbx c
    simp only [coordinateDistance, sitePoint] at h1 h2
    have hd : dist ((u c : ℝ) : AddCircle L.val) ((v c : ℝ) : AddCircle L.val) < 1 := by
      calc
        _ ≤ dist ((u c : ℝ) : AddCircle L.val) ((x c : ℝ) : AddCircle L.val) +
            dist ((x c : ℝ) : AddCircle L.val) ((v c : ℝ) : AddCircle L.val) := dist_triangle _ _ _
        _ < 1 := by rw [dist_comm] at h1; linarith
    have hu' := hu c
    have hv' := hv c
    rw [hL] at hd hu' hv'
    exact integer_circle_close (by omega) hu' hv' hd

end SFLean.Full.W.ACAL26
