module

public import SFLean.Full.NCRI.GeometryNodes
public import Mathlib.Algebra.Order.Round

@[expose] public section

noncomputable section

namespace SFLean.Full.W.LNX025

open SFLean.Full.NCRI

theorem NearestCornerStatement_holds : SFLean.Full.NCRI.NearestCornerStatement := by
  intro x K H
  let a : ℝ := ((H : ℝ) - 1) / 2
  let v : Cell := fun i => round ((K : ℝ) * x i - a)
  refine ⟨v, ?_⟩
  rw [dist_eq_norm]
  let d : R3 := center v + a • (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ))) -
    (K : ℝ) • x
  change ‖d‖ ≤ Real.sqrt 3 / 2
  have hd (i : Fin 3) : |d i| ≤ 1 / 2 := by
    have h := abs_sub_round ((K : ℝ) * x i - a)
    change |(v i : ℝ) + a * 1 - (K : ℝ) * x i| ≤ 1 / 2
    dsimp [v]
    rw [← abs_neg]
    convert h using 1
    congr 1
    ring
  have hs (i : Fin 3) : (d i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (d i)) (by norm_num : (0 : ℝ) ≤ 1/2)).mpr (hd i)
  have hn : ‖d‖ ^ 2 ≤ (3 : ℝ) / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three]
    linarith [hs 0, hs 1, hs 2]
  have hroot := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  nlinarith [norm_nonneg d, Real.sqrt_nonneg (3 : ℝ)]

end SFLean.Full.W.LNX025
