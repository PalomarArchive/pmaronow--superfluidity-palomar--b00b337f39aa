module

public import SFLean.W.SLX007.Parts
public import SFLean.W.SLW006.SplitTransfer
public import SFLean.Full.Area.PartitionNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.SLX007
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

def schedulePartition (β δ : Duration) (k : Fin (slabCount β δ + 1)) : Time :=
  clampTime (SFLean.Full.W.SLW008.cutTime
    (fun j => (slabDuration β δ j).val) k.val / β.val)

theorem schedulePartition_val (β δ : Duration) (hle : δ.val ≤ β.val)
    (k : Fin (slabCount β δ + 1)) :
    (schedulePartition β δ k).val =
      SFLean.Full.W.SLW008.cutTime (fun j => (slabDuration β δ j).val) k.val / β.val := by
  let s := fun j : Fin (slabCount β δ) => (slabDuration β δ j).val
  have hs : ∀ j, 0 ≤ s j := fun j => (slabDuration β δ j).property.le
  have hzero := SFLean.Full.W.SLW008.cutTime_mono s hs (Nat.zero_le k.val)
  have hlast := SFLean.Full.W.SLW008.cutTime_mono s hs
    (show k.val ≤ slabCount β δ by omega)
  rw [SFLean.Full.W.SLW008.cutTime_zero] at hzero
  rw [SFLean.Full.W.SLW008.cutTime_total, (schedule β δ hle).2.2.2.1] at hlast
  change max 0 (min 1 _) = _
  rw [min_eq_right ((div_le_one β.property).2 hlast),
    max_eq_right (div_nonneg hzero β.property.le)]

theorem schedulePartition_valid (β δ : Duration) (hle : δ.val ≤ β.val) :
    SFLean.Full.Area.validPartition (schedulePartition β δ) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    simp [schedulePartition_val β δ hle, SFLean.Full.W.SLW008.cutTime_zero, zeroTime]
  · apply Subtype.ext
    simp [schedulePartition_val β δ hle, SFLean.Full.W.SLW008.cutTime_total,
      (schedule β δ hle).2.2.2.1, β.property.ne', oneTime]
  · intro i j hij
    change (schedulePartition β δ i).val < (schedulePartition β δ j).val
    rw [schedulePartition_val β δ hle, schedulePartition_val β δ hle]
    apply (div_lt_div_iff_of_pos_right β.property).2
    let s := fun k : Fin (slabCount β δ) => (slabDuration β δ k).val
    let k : Fin (slabCount β δ) := ⟨i.val, by have := j.isLt; omega⟩
    have hstep := SFLean.Full.W.SLW008.cutTime_succ s k
    have hmono := SFLean.Full.W.SLW008.cutTime_mono s
      (fun k => (slabDuration β δ k).property.le)
      (show i.val + 1 ≤ j.val from hij)
    have hpos : 0 < s k := (slabDuration β δ k).property
    change SFLean.Full.W.SLW008.cutTime s i.val < SFLean.Full.W.SLW008.cutTime s j.val
    dsimp only [k] at hstep
    linarith

theorem globalTime_eq_segmentTime (β δ : Duration) (hle : δ.val ≤ β.val)
    (j : Fin (slabCount β δ)) (u : Time) :
    globalTime β δ j u = SFLean.Full.Area.segmentTime
      (schedulePartition β δ j.castSucc) (schedulePartition β δ j.succ) u := by
  apply Subtype.ext
  have hglobal := SFLean.Full.W.SLW008.globalTime_physical β δ
    (schedule β δ hle).2.2.2.1 j u
  change _ = (1-u.val) * (schedulePartition β δ j.castSucc).val +
    u.val * (schedulePartition β δ j.succ).val
  rw [schedulePartition_val β δ hle, schedulePartition_val β δ hle]
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [SFLean.Full.W.SLW008.cutTime_succ]
  change _ = (1-u.val) * (prefixDuration β δ j / β.val) +
    u.val * ((prefixDuration β δ j + (slabDuration β δ j).val) / β.val)
  apply (mul_left_cancel₀ β.property.ne')
  rw [hglobal]
  field_simp [β.property.ne']
  ring

def cutPath (N : ℕ) (u v : Time) (x : ContainerPath N) : ContainerPath N :=
  ⟨fun t => x (SFLean.Full.Area.segmentTime u v t), by
    unfold SFLean.Full.Area.segmentTime
    fun_prop⟩

theorem continuous_cutPath (N : ℕ) (u v : Time) : Continuous (cutPath N u v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ContainerPath N × Time =>
    z.1 (SFLean.Full.Area.segmentTime u v z.2))
  unfold SFLean.Full.Area.segmentTime
  fun_prop

theorem cutPath_cat (N : ℕ) (G : Gas N R3) (β δ : Duration)
    (hle : δ.val ≤ β.val) (w : Decomposed N R3 β δ)
    (hw : Compatible β δ w) (j : Fin (slabCount β δ)) :
    cutPath N (schedulePartition β δ j.castSucc) (schedulePartition β δ j.succ)
      (catPath G β δ w) =
        SFLean.Full.W.SLW006.relabelPath N (prefixPermutation w.2 j.val) (w.2 j).2 := by
  have hj := SFLean.Full.W.SLW008.CatGluingStatement_holds N R3 G β δ hle schedule w hw
  ext u i c
  change catPath G β δ w (SFLean.Full.Area.segmentTime _ _ u) i c = _
  rw [← globalTime_eq_segmentTime β δ hle j u]
  exact congrArg (fun x : R3 => x c) (hj j u i)

end SFLean.Full.W.SLX007
