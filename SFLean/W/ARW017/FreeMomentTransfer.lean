module

public import SFLean.Full.Area.MomentNodes
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW017

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem free_area_scaling (halg : AlgebraPackageStatement) (t : Duration)
    (X : R3) (w : Path) :
    singleArea X (freePath t X w) = (2 * t.val) • singleArea 0 w := by
  have ht : 0 ≤ 2 * t.val := mul_nonneg (by norm_num) t.property.le
  simpa only [smul_zero, zero_add, freePath, Real.sq_sqrt ht] using
    halg.2.2.1 0 X (Real.sqrt (2 * t.val)) w

theorem wiener_area_norm_sq (hmem : MemLp (singleArea 0) 2 wiener3)
    (hmom : WienerExactMomentsStatement) :
    (∫ w, ‖singleArea 0 w‖ ^ 2 ∂wiener3) = (3 / 4 : ℝ) := by
  have htrace : (∫ w, ‖singleArea 0 w‖ ^ 2 ∂wiener3) =
      ∑ i : Fin 3, ∫ w, (singleArea 0 w i) ^ 2 ∂wiener3 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integral_finsetSum Finset.univ
      (fun i _ => (hmem.eval_piLp i).integrable_sq)
  rw [htrace]
  simp only [pow_two, fun i => (hmom.2.1 i i).2, delta, ite_true, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem FreeMomentTransferStatement_holds :
    SFLean.Full.Area.FreeMomentTransferStatement := by
  intro halg hconv hmom hend t X
  have hscale := free_area_scaling halg t X
  have hmem := hconv.2.1.const_smul (2 * t.val)
  have hnorm := wiener_area_norm_sq hconv.2.1 hmom
  simp_rw [hscale]
  refine ⟨hmem, ?_, hmem.integrable_norm_pow (by norm_num), ?_, ?_⟩
  · rw [integral_smul, hmom.1, smul_zero]
  · simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [integral_const_mul, hnorm]
    ring
  · intro g hg hgmem
    obtain ⟨hgi, hgz⟩ := hend g hg hgmem
    have hcomm (w : Path) : g (w oneTime) • ((2 * t.val) • singleArea 0 w) =
        (2 * t.val) • (g (w oneTime) • singleArea 0 w) := by
      rw [smul_smul, smul_smul, mul_comm]
    simp_rw [hcomm]
    refine ⟨hgi.smul (2 * t.val), ?_⟩
    rw [integral_smul, hgz, smul_zero]

end SFLean.Full.W.ARW017
