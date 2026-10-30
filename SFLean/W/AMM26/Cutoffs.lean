module

public import SFLean.Full.Contrib.AMM.TraceLeaves
public import SFLean.W.LTX043.Geometry

@[expose] public section

noncomputable section
open scoped BigOperators Topology
open Set Filter

namespace SFLean.Full.W.AMM26
open SFLean.Full.Defs.Paths (R3)
open SFLean.Full.Thermal.Slab

theorem distance_lipschitz (g : Geometry) (z : R3) :
    LipschitzWith 1 (fun x => distance g x z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  cases g with
  | container U =>
    simpa only [distance, one_mul, NNReal.coe_one, ← dist_eq_norm] using
      dist_dist_dist_le_left x y z
  | torus L =>
    have h := dist_dist_dist_le_left
      (WithLp.toLp 2 (SFLean.Full.Defs.Paths.project L x))
      (WithLp.toLp 2 (SFLean.Full.Defs.Paths.project L y))
      (WithLp.toLp 2 (SFLean.Full.Defs.Paths.project L z))
    have heq (u v : SFLean.Full.Defs.Paths.Torus L) :
        dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) =
          SFLean.Full.Defs.Paths.torusDistance L u v := PiLp.dist_eq_of_L2 _ _
    simp only [heq] at h
    exact h.trans (by simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      LTX043.torus_project_le L x y)

theorem distanceTo_minimum (g : Geometry) (A : Finset Site) (hA : A.Nonempty) (x : R3) :
    ∃ v ∈ A, distanceTo g A x = distance g x (center v) := by
  obtain ⟨v, hv, hm⟩ := A.exists_min_image (fun v => distance g x (center v)) hA
  refine ⟨v, hv, ?_⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨v, hv, rfl⟩, ?_⟩
  rintro t ⟨w, hw, rfl⟩
  exact hm w hw

theorem distanceTo_le (g : Geometry) (A : Finset Site) (x : R3) (v : Site) (hv : v ∈ A) :
    distanceTo g A x ≤ distance g x (center v) := by
  change sInf {t : ℝ | ∃ w ∈ A, t = distance g x (center w)} ≤ _
  apply csInf_le _ (show distance g x (center v) ∈
    {t : ℝ | ∃ w ∈ A, t = distance g x (center w)} from ⟨v, hv, rfl⟩)
  refine ⟨0, ?_⟩
  rintro t ⟨w, _, rfl⟩
  cases g <;> exact (by first | exact Real.sqrt_nonneg _ | exact norm_nonneg _)

theorem distanceTo_lipschitz (g : Geometry) (A : Finset Site) (hA : A.Nonempty) :
    LipschitzWith 1 (distanceTo g A) := by
  have hb (x y : R3) : distanceTo g A x - distanceTo g A y ≤ dist x y := by
    obtain ⟨v, hv, heq⟩ := distanceTo_minimum g A hA y
    have h := (distance_lipschitz g (center v)).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
    have h' := (abs_le.mp h).2
    have hmin := distanceTo_le g A x v hv
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_le.mpr ⟨by have := hb y x; rw [dist_comm] at this; linarith, hb x y⟩

theorem cutoff_lipschitz (g : Geometry) (A : Finset Site) (hA : A.Nonempty) (n : ℕ) :
    LipschitzWith 1 (cutoff g A n) := by
  have h : LipschitzWith 1 (fun x => 32 * ((n : ℝ) + 1) + 1 - distanceTo g A x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_left] using (distanceTo_lipschitz g A hA).dist_le_mul x y
  exact (h.const_min 1).const_max 0

theorem cutoff_zero_near (g : Geometry) (A : Finset Site) (n : ℕ) (x : R3)
    (hx : x ∉ neighborhood g A n) :
    ∀ᶠ y in 𝓝 x, cutoff g A n y = 0 := by
  have hx' : 32 * ((n : ℝ) + 1) + 1 < distanceTo g A x := by
    have : 32 * ((n : ℝ) + 1) + 2 ≤ distanceTo g A x := le_of_not_gt hx
    linarith
  have hnear := (F2SAN005.continuous_distanceTo g A).continuousAt
    (isOpen_Ioi.mem_nhds hx')
  filter_upwards [hnear] with y hy
  have hy' : 32 * ((n : ℝ) + 1) + 1 < distanceTo g A y := hy
  unfold cutoff
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

end SFLean.Full.W.AMM26
