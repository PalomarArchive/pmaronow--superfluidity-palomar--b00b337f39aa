module

public import SFLean.Full.Magnetic.AreaInputs
public import SFLean.Full.Area.AlgebraProofs

@[expose] public section

/-! Time reversal for the fixed dyadic area representative. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.MGX017
open SFLean.Full.Defs.Paths

theorem cross3_reverse_edge (P Q a : R3) :
    cross3 (Q-a) (P-Q) = -cross3 (P-a) (Q-P) := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct, PiLp.neg_apply] <;> ring

theorem reverseTime_meshTime (m k : ℕ) (hk : k ≤ 2^m) :
    SFLean.Full.Area.reverseTime (meshTime m k) = meshTime m (2^m-k) := by
  apply Subtype.ext
  have hp : (0 : ℝ) < (2 : ℝ)^m := by positivity
  have hkr : (k : ℝ) ≤ (2 : ℝ)^m := by exact_mod_cast hk
  have hsub : ((2^m-k : ℕ) : ℝ) = (2 : ℝ)^m-k := by
    simp only [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat]
  have hle : (k : ℝ)/(2 : ℝ)^m ≤ 1 := (div_le_one hp).2 hkr
  have hrle : ((2^m-k : ℕ) : ℝ)/(2 : ℝ)^m ≤ 1 := by
    rw [hsub]
    exact (div_le_one hp).2 (sub_le_self _ (Nat.cast_nonneg k))
  change 1-min 1 ((k : ℝ)/(2 : ℝ)^m) = min 1 (((2^m-k : ℕ) : ℝ)/(2 : ℝ)^m)
  rw [min_eq_right hle, min_eq_right hrle, hsub]
  field_simp

theorem singleLeftSum_reverse (m : ℕ) (a : R3) (x : C(Time, R3)) :
    singleLeftSum m a (SFLean.Full.Area.reversePath x) = -singleLeftSum m a x := by
  unfold singleLeftSum
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  calc
    _ = ∑ k ∈ Finset.range (2^m),
        -cross3 (x (meshTime m (2^m-1-k))-a)
          (x (meshTime m (2^m-1-k+1))-x (meshTime m (2^m-1-k))) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hlt : k < 2^m := Finset.mem_range.mp hk
      change cross3 (x (SFLean.Full.Area.reverseTime (meshTime m k))-a)
        (x (SFLean.Full.Area.reverseTime (meshTime m (k+1)))-
          x (SFLean.Full.Area.reverseTime (meshTime m k))) = _
      rw [reverseTime_meshTime m k (by omega),
        reverseTime_meshTime m (k+1) (by omega)]
      have h1 : 2^m-1-k+1 = 2^m-k := by omega
      have h2 : 2^m-1-k = 2^m-(k+1) := by omega
      rw [h1, h2]
      exact cross3_reverse_edge _ _ _
    _ = _ := Finset.sum_range_reflect
      (fun k => -cross3 (x (meshTime m k)-a)
        (x (meshTime m (k+1))-x (meshTime m k))) (2^m)

theorem singleArea_reverse (a : R3) (x : C(Time, R3)) :
    singleArea a (SFLean.Full.Area.reversePath x) = -singleArea a x := by
  classical
  by_cases h : SFLean.Full.Area.converges a x
  · apply SFLean.Full.Area.singleArea_eq_of_tendsto
    simpa only [singleLeftSum_reverse] using (SFLean.Full.Area.singleArea_tendsto h).neg
  · have hr : ¬SFLean.Full.Area.converges a (SFLean.Full.Area.reversePath x) := by
      rintro ⟨v, hv⟩
      apply h
      refine ⟨-v, ?_⟩
      simpa only [singleLeftSum_reverse, neg_neg] using hv.neg
    simp only [SFLean.Full.Area.converges] at h hr
    simp only [singleArea, ite_eq_right h, ite_eq_right hr, neg_zero]

theorem reverse_containerParticlePath {N : ℕ} (x : ContainerPath N) (i : Fin N) :
    containerParticlePath N (SFLean.Full.Magnetic.piece x oneTime zeroTime) i =
      SFLean.Full.Area.reversePath (containerParticlePath N x i) := by
  apply ContinuousMap.ext
  intro s
  change x (SFLean.Full.Magnetic.clampTime
    ((1-s.val)*oneTime.val+s.val*zeroTime.val)) i =
      x (SFLean.Full.Area.reverseTime s) i
  have ht : SFLean.Full.Magnetic.clampTime
      ((1-s.val)*oneTime.val+s.val*zeroTime.val) = SFLean.Full.Area.reverseTime s := by
    apply Subtype.ext
    change min 1 (max 0 ((1-s.val)*1+s.val*0)) = 1-s.val
    rw [mul_one, mul_zero, add_zero, max_eq_right (sub_nonneg.mpr s.property.2),
      min_eq_right (by linarith [s.property.1])]
  exact congrArg (fun t => x t i) ht

theorem euclideanArea_reverse {N : ℕ} (a : R3) (x : ContainerPath N) :
    SFLean.Full.Magnetic.euclideanArea a (SFLean.Full.Magnetic.piece x oneTime zeroTime) =
      -SFLean.Full.Magnetic.euclideanArea a x := by
  unfold SFLean.Full.Magnetic.euclideanArea
  simp_rw [reverse_containerParticlePath, singleArea_reverse]
  rw [Finset.sum_neg_distrib]

theorem N5ReversalStatement_holds : SFLean.Full.Magnetic.N5ReversalStatement := by
  intro N β X Y a
  exact Filter.Eventually.of_forall (fun x => euclideanArea_reverse a x)

end SFLean.Full.W.MGX017
