module

public import SFLean.W.ARW019.Moments
public import SFLean.W.ARW019.FinitePartition

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW019
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem PartitionRefinementEnergyStatement_holds :
    SFLean.Full.Area.PartitionRefinementEnergyStatement := by
  intro n m p q hp hq hpq
  refine ⟨refinement_memLp p q, ?_⟩
  obtain ⟨g, hg, hdecomp⟩ := partition_refinement_decomposition hp hq hpq
  let a : Fin m → Time := fun k => p (g k).castSucc
  let s : Fin m → Time := fun k => q k.castSucc
  let t : Fin m → Time := fun k => q k.succ
  let F : Fin m → Noise3 → R3 := fun k => incrementCross (a k) (s k) (s k) (t k)
  have has (k : Fin m) : a k ≤ s k := (hg k).1
  have hst (k : Fin m) : s k ≤ t k := hq.2.2.monotone (Fin.castSucc_le_succ k)
  have hF (k : Fin m) : MemLp (F k) 2 noise3Law := incrementCross_memLp _ _ _ _
  have hdisjoint (k l : Fin m) (hkl : k < l) : t k ≤ s l := by
    apply hq.2.2.monotone
    change k.val + 1 ≤ l.val
    change k.val < l.val at hkl
    omega
  have horth (k l : Fin m) (hkl : k ≠ l) (c : Fin 3) :
      (∫ ξ, F k ξ c * F l ξ c ∂noise3Law) = 0 := by
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · exact incrementTriangle_orthogonal _ _ _ _ _ _
        (has k) (hst k) (has l) (hst l) (hdisjoint k l hlt) c
    · simpa only [mul_comm] using incrementTriangle_orthogonal _ _ _ _ _ _
        (has l) (hst l) (has k) (hst k) (hdisjoint l k hgt) c
  have hlocal (k : Fin m) :
      (∫ ξ, ‖F k ξ‖^2 ∂noise3Law) =
        6 * ((s k).val - (a k).val) * ((t k).val - (s k).val) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ (fun c _ => ((hF k).eval_piLp c).integrable_sq)]
    simp_rw [show ∀ c : Fin 3, (∫ ξ, (F k ξ c)^2 ∂noise3Law) =
      2 * ((s k).val - (a k).val) * ((t k).val - (s k).val) from
      fun c => incrementTriangle_sq _ _ _ (has k) (hst k) c]
    simp
    ring
  have hlag (k : Fin m) : (s k).val - (a k).val ≤ partitionMesh p := by
    have hmesh := interval_le_mesh p (g k)
    have hend : (s k).val ≤ (p (g k).succ).val := (hst k).trans (hg k).2
    change (s k).val - (p (g k).castSucc).val ≤ partitionMesh p
    linarith
  have hsum : (∫ ξ, ‖∑ k, F k ξ‖^2 ∂noise3Law) ≤ 6 * partitionMesh p := by
    rw [norm_sq_sum_integral F hF horth]
    simp_rw [hlocal]
    calc
      _ ≤ ∑ k : Fin m, 6 * partitionMesh p * ((t k).val - (s k).val) := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hlag k) (by norm_num))
          (sub_nonneg.mpr (hst k))
      _ = 6 * partitionMesh p := by
        rw [← Finset.mul_sum]
        change (6 * partitionMesh p) *
          (∑ k : Fin m, ((q k.succ).val - (q k.castSucc).val)) = _
        rw [partition_total_length hq, mul_one]
  have hmeas : AEStronglyMeasurable
      (fun w => ‖partitionSum q 0 w - partitionSum p 0 w‖^2) wiener3 :=
    (refinement_memLp p q).aestronglyMeasurable.norm.pow 2
  rw [wiener3, integral_map measurable_seriesPath.aemeasurable hmeas]
  simp_rw [hdecomp]
  change (∫ ξ, ‖(1/2 : ℝ) • ∑ k, F k ξ‖^2 ∂noise3Law) ≤ _
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2),
    mul_pow]
  rw [integral_const_mul]
  calc
    _ ≤ (1/2 : ℝ)^2 * (6 * partitionMesh p) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring

end SFLean.Full.W.ARW019
