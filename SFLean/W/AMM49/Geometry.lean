module

public import SFLean.Full.Fix2.THM2.Trace
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.AMM49
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem distance_nonneg (g : Geometry) (x y : R3) : 0 ≤ distance g x y := by
  cases g with
  | torus L => exact Real.sqrt_nonneg _
  | container U => exact norm_nonneg _

theorem distance_le_add (g : Geometry) (x y z : R3) :
    distance g x z ≤ distance g y z + dist x y := by
  cases g with
  | container U =>
    simpa only [distance, dist_eq_norm, add_comm] using norm_sub_le_norm_sub_add_norm_sub x y z
  | torus L =>
    have hp : torusDistance L (project L x) (project L y) ≤ dist x y := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, torusDistance]
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro c _
      apply (sq_le_sq₀ dist_nonneg (norm_nonneg _)).mpr
      change dist (x c : AddCircle L.val) (y c : AddCircle L.val) ≤ ‖x c - y c‖
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      exact QuotientAddGroup.norm_mk_le_norm
    have he (a b : Torus L) : torusDistance L a b =
        dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) :=
      (PiLp.dist_eq_of_L2 _ _).symm
    change torusDistance L _ _ ≤ torusDistance L _ _ + dist x y
    calc
      _ ≤ torusDistance L (project L x) (project L y) +
          torusDistance L (project L y) (project L z) := by
        simp only [he]
        exact dist_triangle _ _ _
      _ ≤ _ := by linarith

theorem distanceTo_lipschitz (g : Geometry) (A : Finset Site) (hA : A.Nonempty) :
    LipschitzWith 1 (distanceTo g A) := by
  have hb (x : R3) : BddBelow {a : ℝ | ∃ v ∈ A, a = distance g x (center v)} := by
    refine ⟨0, ?_⟩
    rintro a ⟨v, _, rfl⟩
    exact distance_nonneg g x (center v)
  apply LipschitzWith.of_le_add_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply sub_le_iff_le_add.mp
  apply le_csInf
  · obtain ⟨v, hv⟩ := hA
    exact ⟨_, v, hv, rfl⟩
  · rintro a ⟨v, hv, rfl⟩
    apply sub_le_iff_le_add.mpr
    exact (csInf_le (hb x) ⟨v, hv, rfl⟩).trans (distance_le_add g x y (center v))

theorem cutoff_bounds (g : Geometry) (A : Finset Site) (n : ℕ) (x : R3) :
    0 ≤ cutoff g A n x ∧ cutoff g A n x ≤ 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cutoff_lipschitz (g : Geometry) (A : Finset Site) (hA : A.Nonempty) (n : ℕ) :
    LipschitzWith 1 (cutoff g A n) := by
  have h : LipschitzWith 1 (fun x => 32*((n:ℝ)+1)+1-distanceTo g A x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_left, NNReal.coe_one, one_mul] using
      (distanceTo_lipschitz g A hA).dist_le_mul x y
  exact (h.const_min 1).const_max 0

theorem project_period (L : Length) (x : R3) (v : Site) :
    project L (x + L.val • integerVector v) = project L x := by
  funext c
  simp [project, integerVector]
  exact ⟨v c, by simp [zsmul_eq_mul, mul_comm]⟩

theorem cutoff_period (L : Length) (A : Finset Site) (n : ℕ) (x : R3) (v : Site) :
    cutoff (.torus L) A n (x + L.val • integerVector v) = cutoff (.torus L) A n x := by
  simp only [cutoff, distanceTo, distance, project_period]

end SFLean.Full.W.AMM49
