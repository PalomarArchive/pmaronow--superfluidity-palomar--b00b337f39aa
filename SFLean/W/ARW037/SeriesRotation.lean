module

public import SFLean.Full.Area.RotationNodes
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section

/-! Orthogonal maps commute with the concrete Gaussian path series on its
coordinatewise summability event. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW037

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem rotation_apply_coordinates (Q : Orthogonal) (x : R3) (i : Fin 3) :
    Q x i = ∑ j, rotationMatrix Q i j * x j := by
  have hx : x = ∑ j, x j • WithLp.toLp 2 (Pi.single j 1) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, rotationMatrix, mul_comm]

theorem level_rotateNoise (Q : Orthogonal) (ξ : Noise3) (n : ℕ) (i : Fin 3) :
    level n (rotateNoise Q ξ i) =
      ∑ j, rotationMatrix Q i j • level n (ξ j) := by
  ext s
  simp only [level, rotateNoise, rotation_apply_coordinates, coefficient,
    ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem wienerPath_rotateNoise (Q : Orthogonal) (ξ : Noise3)
    (hξ : ∀ j, Summable (fun n => level n (ξ j))) (i : Fin 3) :
    wienerPath (rotateNoise Q ξ i) =
      ∑ j, rotationMatrix Q i j • wienerPath (ξ j) := by
  have hs : HasSum (fun n => level n (rotateNoise Q ξ i))
      (∑ j, rotationMatrix Q i j • ∑' n, level n (ξ j)) := by
    simp only [level_rotateNoise]
    exact hasSum_sum fun j _ => (hξ j).hasSum.const_smul _
  unfold wienerPath
  rw [hs.tsum_eq]
  ext s
  simp [rotateNoise, rotation_apply_coordinates, coefficient,
    Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]

theorem seriesPath_rotateNoise (Q : Orthogonal) (ξ : Noise3)
    (hξ : ∀ j, Summable (fun n => level n (ξ j))) :
    seriesPath (rotateNoise Q ξ) = rotatePath Q (seriesPath ξ) := by
  ext s i
  change wienerPath (rotateNoise Q ξ i) s =
    Q (WithLp.toLp 2 (fun j => wienerPath (ξ j) s)) i
  rw [wienerPath_rotateNoise Q ξ hξ i, rotation_apply_coordinates]
  simp

theorem ae_summable_coordinates (hseries : GaussianSeriesStatement) :
    ∀ᵐ ξ ∂noise3Law, ∀ j, Summable (fun n => level n (ξ j)) := by
  have : IsProbabilityMeasure noiseLaw := by
    unfold noiseLaw
    infer_instance
  apply ae_all_iff.mpr
  intro j
  exact (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin 3 => noiseLaw) (i := j)) hseries.2.1

theorem SeriesRotationStatement_holds : SFLean.Full.Area.SeriesRotationStatement := by
  intro hseries Q
  filter_upwards [ae_summable_coordinates hseries] with ξ hξ
  exact seriesPath_rotateNoise Q ξ hξ

end SFLean.Full.W.ARW037
