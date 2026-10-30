module

public import SFLean.W.ARW023.Grid
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.ARW023
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem cross3_add_right (v x y : R3) : cross3 v (x+y) = cross3 v x + cross3 v y := by
  ext i
  fin_cases i <;>
    simp [cross3, cross_apply, PiLp.add_apply] <;> ring

theorem cross3_sum {ι : Type*} (s : Finset ι) (v : R3) (f : ι → R3) :
    cross3 v (∑ i ∈ s, f i) = ∑ i ∈ s, cross3 v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cross3_zero_right]
  | @insert i s hi h => simp only [Finset.sum_insert hi, cross3_add_right, h]

theorem sum_differences (n : ℕ) (f : Fin (n+1) → R3) :
    ∑ k : Fin n, (f k.succ-f k.castSucc) = f (Fin.last n)-f 0 := by
  rw [Finset.sum_sub_distrib]
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa only [add_comm] using (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)

theorem pieceArea_reference (halg : AlgebraPackageStatement) {n : ℕ}
    {p : Fin (n+1) → Time} (hp : validPartition p) (w : Path)
    (hw : ∀ k : Fin n, converges 0 (Area.segment (p k.castSucc) (p k.succ) w))
    (a : R3) :
    pieceArea p a w = pieceArea p 0 w +
      (1/2:ℝ) • cross3 (0-a) (w oneTime-w zeroTime) := by
  have hshift (k : Fin n) :
      singleArea a (Area.segment (p k.castSucc) (p k.succ) w) =
        singleArea 0 (Area.segment (p k.castSucc) (p k.succ) w) +
          (1/2:ℝ) • cross3 (0-a) (w (p k.succ)-w (p k.castSucc)) := by
    simpa only [Area.segment, ContinuousMap.coe_mk, segmentTime_one, segmentTime_zero]
      using halg.2.1 0 a (Area.segment (p k.castSucc) (p k.succ) w) (hw k)
  unfold pieceArea
  simp_rw [hshift]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← cross3_sum,
    sum_differences n (fun k => w (p k)), hp.1, hp.2.1]

theorem WienerAdditivityStatement_holds : SFLean.Full.Area.WienerAdditivityStatement := by
  intro hind hcut halg hconv hsegment _hpoly n p hp
  have hL2 := hind (fun m => n*2^m) (cutGrid p) (cutGrid_valid hp)
    (cutGrid_mesh_tendsto hp)
  have hm : TendstoInMeasure wiener3 (fun m w => partitionSum (cutGrid p m) 0 w)
      atTop (singleArea 0) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) hL2
  obtain ⟨s,hs,hsub⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [hconv.1, hcut halg hconv hsegment n p hp, hsub] with w hw hc hl
  have hlim : Tendsto (fun m => partitionSum (cutGrid p m) 0 w)
      atTop (𝓝 (pieceArea p 0 w)) := by
    simp_rw [cutGrid_sum]
    exact tendsto_finsetSum _ (fun k _ => singleArea_tendsto (hc 0 k))
  have heq : singleArea 0 w = pieceArea p 0 w :=
    tendsto_nhds_unique hl (hlim.comp hs.tendsto_atTop)
  intro a
  rw [halg.2.1 0 a w ⟨_,hw.2 0⟩, pieceArea_reference halg hp w (hc 0), heq]

end SFLean.Full.W.ARW023
