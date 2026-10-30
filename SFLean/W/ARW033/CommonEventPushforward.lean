module

public import SFLean.Full.Area.PartitionNodes
public import SFLean.W.PATH006.AreaGeometry

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace SFLean.Full.W.ARW033
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem continuous_segment (u v : Time) : Continuous (segment u v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Path × Time => z.1 (segmentTime u v z.2))
  unfold segmentTime
  fun_prop

theorem segment_zero (u v : Time) (x : Path) : segment u v x zeroTime = x u := by
  change x (segmentTime u v zeroTime) = x u
  congr 1
  apply Subtype.ext
  simp [segmentTime, zeroTime]

theorem segment_one (u v : Time) (x : Path) : segment u v x oneTime = x v := by
  change x (segmentTime u v oneTime) = x v
  congr 1
  apply Subtype.ext
  simp [segmentTime, oneTime]

theorem converges_reference {x : Path} {a : R3} (h : converges 0 x) :
    converges a x := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v - (1/2 : ℝ) • cross3 (a-0) (x oneTime-x zeroTime), ?_⟩
  simp_rw [SFLean.Full.W.PATH006.leftSum_origin (o := 0) (o' := a)]
  exact hv.sub_const _

theorem partition_displacement {n : ℕ} (p : Fin (n+1) → Time)
    (hp : validPartition p) (x : Path) :
    ∑ k : Fin n, (segment (p k.castSucc) (p k.succ) x oneTime -
      segment (p k.castSucc) (p k.succ) x zeroTime) = x oneTime - x zeroTime := by
  simp_rw [segment_zero, segment_one]
  rw [Finset.sum_sub_distrib, ← hp.1, ← hp.2.1]
  apply sub_eq_sub_iff_add_eq_add.mpr
  have h := (Fin.sum_univ_succ (fun i => x (p i))).symm.trans
    (Fin.sum_univ_castSucc (fun i => x (p i)))
  simpa only [add_comm] using h

theorem pieceArea_reference {n : ℕ} (p : Fin (n+1) → Time)
    (hp : validPartition p) (x : Path)
    (hx : ∀ k : Fin n, converges 0 (segment (p k.castSucc) (p k.succ) x)) (a : R3) :
    pieceArea p a x = pieceArea p 0 x -
      (1/2 : ℝ) • cross3 a (x oneTime-x zeroTime) := by
  unfold pieceArea
  simp_rw [SFLean.Full.W.PATH006.singleArea_origin 0 a _ (hx _), sub_zero]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
  congr 2
  change (∑ k : Fin n, SFLean.Full.W.PATH006.crossLeft a
    (segment (p k.castSucc) (p k.succ) x oneTime -
      segment (p k.castSucc) (p k.succ) x zeroTime)) =
    SFLean.Full.W.PATH006.crossLeft a (x oneTime-x zeroTime)
  rw [← map_sum, partition_displacement p hp x]

theorem partitionFacts_reference {n : ℕ} (p : Fin (n+1) → Time)
    (hp : validPartition p) (x : Path)
    (hx : converges 0 x ∧
      (∀ k : Fin n, converges 0 (segment (p k.castSucc) (p k.succ) x)) ∧
      singleArea 0 x = pieceArea p 0 x) :
    ∀ a : R3, converges a x ∧
      (∀ k : Fin n, converges a (segment (p k.castSucc) (p k.succ) x)) ∧
      singleArea a x = pieceArea p a x := by
  intro a
  refine ⟨converges_reference hx.1, fun k => converges_reference (hx.2.1 k), ?_⟩
  rw [SFLean.Full.W.PATH006.singleArea_origin 0 a x hx.1, sub_zero,
    pieceArea_reference p hp x hx.2.1 a, hx.2.2]

theorem measurableSet_partitionFacts_zero (hB : AreaBorelStatement)
    {n : ℕ} (p : Fin (n+1) → Time) :
    MeasurableSet {x : Path | converges 0 x ∧
      (∀ k : Fin n, converges 0 (segment (p k.castSucc) (p k.succ) x)) ∧
      singleArea 0 x = pieceArea p 0 x} := by
  have hpieces : Measurable (pieceArea p 0) := by
    unfold pieceArea
    exact Finset.measurable_sum _ fun k _ =>
      (hB 0).1.comp (continuous_segment (p k.castSucc) (p k.succ)).measurable
  have hconv : MeasurableSet {x : Path |
      ∀ k : Fin n, converges 0 (segment (p k.castSucc) (p k.succ) x)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      (hB 0).2.preimage (continuous_segment (p k.castSucc) (p k.succ)).measurable
  exact (hB 0).2.inter (hconv.inter (measurableSet_eq_fun (hB 0).1 hpieces))

theorem measurableSet_partitionFacts (hB : AreaBorelStatement)
    {n : ℕ} (p : Fin (n+1) → Time) (hp : validPartition p) :
    MeasurableSet {x : Path | ∀ a : R3, converges a x ∧
      (∀ k : Fin n, converges a (segment (p k.castSucc) (p k.succ) x)) ∧
      singleArea a x = pieceArea p a x} := by
  have heq : {x : Path | ∀ a : R3, converges a x ∧
      (∀ k : Fin n, converges a (segment (p k.castSucc) (p k.succ) x)) ∧
      singleArea a x = pieceArea p a x} =
      {x : Path | converges 0 x ∧
      (∀ k : Fin n, converges 0 (segment (p k.castSucc) (p k.succ) x)) ∧
      singleArea 0 x = pieceArea p 0 x} := by
    ext x
    exact ⟨fun h => h 0, partitionFacts_reference p hp x⟩
  rw [heq]
  exact measurableSet_partitionFacts_zero hB p

theorem CommonEventPushforwardStatement_holds :
    SFLean.Full.Area.CommonEventPushforwardStatement := by
  intro hB hcommon hlaw t X Y n p hp
  obtain ⟨E, _hE, hnull, hgood⟩ := hcommon n p hp
  have hEae : ∀ᵐ w ∂wiener3, w ∈ E := hnull
  rw [← (hlaw t X Y).map_eq]
  apply (ae_map_iff (hlaw t X Y).aemeasurable (measurableSet_partitionFacts hB p hp)).mpr
  filter_upwards [hEae] with w hw
  exact hgood w hw t X Y

end SFLean.Full.W.ARW033
