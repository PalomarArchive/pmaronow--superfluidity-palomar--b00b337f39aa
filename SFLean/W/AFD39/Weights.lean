module

public import SFLean.W.AFD39.Lattice

@[expose] public section

noncomputable section
open Classical Set
open scoped BigOperators

namespace SFLean.Full.W.AFD39
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem siteWeight_nonneg (g : Geometry) (A : Finset Site) (v : Site) :
    0 ≤ siteWeight g A v := by
  unfold siteWeight
  split_ifs <;> positivity

theorem siteWeight_le_kernels (g : Geometry) (A : Finset Site) (hA : A.Nonempty)
    (v : Site) : siteWeight g A v ≤ ∑ w ∈ A, siteKernel g w v := by
  by_cases hv : siteValid g v
  · obtain ⟨w, hw, he⟩ := distanceTo_attained g A hA (sitePoint v)
    rw [siteWeight, ite_eq_left hv, he]
    have hh := Finset.single_le_sum
      (f := fun w => siteKernel g w v) (fun w _ => siteKernel_nonneg g w v) hw
    simpa only [siteKernel, ite_eq_left hv] using hh
  · rw [siteWeight, ite_eq_right hv]
    exact Finset.sum_nonneg (fun w _ => siteKernel_nonneg g w v)

theorem siteWeight_summable (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (hA : A.Nonempty) : Summable (siteWeight g A) := by
  have hs : Summable (fun v => ∑ w ∈ A, siteKernel g w v) :=
    summable_sum (fun w _ => siteKernel_summable g hg w)
  exact hs.of_nonneg_of_le (siteWeight_nonneg g A) (siteWeight_le_kernels g A hA)

theorem siteWeight_tsum_le (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (hA : A.Nonempty) :
    (∑' v, siteWeight g A v) ≤ latticeConstant * (A.card : ℝ) := by
  calc
    _ ≤ ∑' v, ∑ w ∈ A, siteKernel g w v :=
      (siteWeight_summable g hg A hA).tsum_le_tsum (siteWeight_le_kernels g A hA)
        (summable_sum (fun w _ => siteKernel_summable g hg w))
    _ = ∑ w ∈ A, ∑' v, siteKernel g w v :=
      Summable.tsum_finsetSum (fun w _ => siteKernel_summable g hg w)
    _ ≤ ∑ _w ∈ A, latticeConstant :=
      Finset.sum_le_sum (fun w _ => siteKernel_tsum_le g hg w)
    _ = _ := by simp [mul_comm]

theorem weighted_cells_eq (g : Geometry) (A : Finset Site) {j : ℕ} (X : Config j) :
    (∑' v, siteWeight g A v * (cellCount g Finset.univ v X : ℝ)) =
      ∑ i, siteWeight g A (cellIndex g (X i)) := by
  let s := Finset.univ.image (fun i => cellIndex g (X i))
  calc
    _ = ∑ v ∈ s, siteWeight g A v * (cellCount g Finset.univ v X : ℝ) := by
      apply tsum_eq_sum
      intro v hv
      rw [THW045.cellCount_eq_zero_of_not_mem_image Finset.univ X v hv]
      simp
    _ = ∑ i, ∑ v ∈ s, if cellIndex g (X i) = v then siteWeight g A v else 0 := by
      simp_rw [THW045.cellCount_eq_sum_ite, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [s]

theorem weightedCount_le_cells (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (hA : A.Nonempty) {j : ℕ} (X : Config j) :
    weightedCount g A X ≤ Real.exp 1 *
      ∑' v, siteWeight g A v * (cellCount g Finset.univ v X : ℝ) := by
  rw [weighted_cells_eq, Finset.mul_sum, weightedCount, ite_eq_right hA.ne_empty]
  apply Finset.sum_le_sum
  intro i _
  rw [siteWeight, ite_eq_left (cellIndex_valid g hg (X i)), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht := distanceTo_triangle g A hA (sitePoint (cellIndex g (X i))) (X i)
  have hc := cellIndex_distance g hg (X i)
  rw [distance_comm] at ht
  linarith

theorem LatticeWeightsStatement_holds : SFLean.Full.Contrib.AFD.LatticeWeightsStatement := by
  refine ⟨latticeConstant, latticeConstant_pos, ?_⟩
  intro g hg A hA _
  exact ⟨siteWeight_summable g hg A hA, siteWeight_tsum_le g hg A hA,
    fun j X => weightedCount_le_cells g hg A hA X⟩

end SFLean.Full.W.AFD39
