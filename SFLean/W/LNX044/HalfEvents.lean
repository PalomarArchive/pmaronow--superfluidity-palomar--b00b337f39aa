module

public import SFLean.Full.NCRI.LocalNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.W.PATH008.KernelMeasurable
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX044

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem diameterOn_le (A : Set Time) (z w : Path) :
    diameterOn z A ≤ diameterOn w A + 2 * dist z w := by
  apply Metric.diam_le_of_forall_dist_le
  · exact add_nonneg Metric.diam_nonneg (mul_nonneg (by norm_num) dist_nonneg)
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have h := dist_triangle4 (z s) (w s) (w t) (z t)
    have hw := Metric.dist_le_diam_of_mem
      ((isCompact_univ.image w.continuous).isBounded.subset (image_mono (subset_univ A)))
      (mem_image_of_mem w hs) (mem_image_of_mem w ht)
    have hs' := ContinuousMap.dist_apply_le_dist (f := z) (g := w) s
    have ht' := ContinuousMap.dist_apply_le_dist (f := w) (g := z) t
    rw [dist_comm w z] at ht'
    change dist (z s) (z t) ≤ _
    dsimp [diameterOn] at *
    linarith

theorem continuous_diameterOn (A : Set Time) : Continuous (fun z : Path => diameterOn z A) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change dist (diameterOn z A) (diameterOn w A) ≤ (2 : ℝ) * dist z w
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith [diameterOn_le A z w], by
    have h := diameterOn_le A w z
    rw [dist_comm w z] at h
    linarith⟩

theorem continuous_oscillation (p : Parameters) (k : ℕ) : Continuous (fun z => oscillation p z k) :=
  (continuous_diameterOn (window p k)).div_const _

theorem halfMinus_closed (p : Parameters) : IsClosed {q : R3 × Path | halfMinus p q.1 q.2} := by
  unfold halfMinus
  refine (isClosed_eq (by fun_prop) continuous_fst).inter ?_
  refine IsClosed.inter ?_ ?_
  · change IsClosed {q : R3 × Path | ∀ s : Time, s.val ≤ (1/2 : ℝ) → ‖q.2 s-q.2 0‖ ≤ 20}
    simpa only [← ofPred_forall] using isClosed_iInter fun s : Time => isClosed_iInter fun _ : s.val ≤ (1/2 : ℝ) =>
      isClosed_le (by fun_prop : Continuous (fun q : R3 × Path => ‖q.2 s-q.2 0‖)) continuous_const
  refine IsClosed.inter ?_ ?_
  · change IsClosed {q : R3 × Path | ∀ k ∈ Finset.range (halfMesh p), oscillation p q.2 k ≤ D p ^ (1/12 : ℝ)}
    simpa only [← ofPred_forall, Function.comp_def] using isClosed_iInter fun k : ℕ => isClosed_iInter fun _ : k ∈ Finset.range (halfMesh p) =>
      isClosed_le ((continuous_oscillation p k).comp continuous_snd) (continuous_const (y := D p ^ (1/12 : ℝ)))
  refine IsClosed.inter ?_ ?_
  · exact isClosed_le
      ((continuous_finset_sum _ fun k _ =>
        (continuous_const.add ((continuous_oscillation p k).comp continuous_snd)).pow 3).div_const _) continuous_const
  · exact isClosed_le ((continuous_diameterOn (firstWindow p)).comp continuous_snd) continuous_const

theorem halfPlus_closed (p : Parameters) : IsClosed {q : R3 × Path | halfPlus p q.1 q.2} := by
  unfold halfPlus
  refine (isClosed_eq (by fun_prop) continuous_fst).inter ?_
  refine IsClosed.inter ?_ ?_
  · change IsClosed {q : R3 × Path | ∀ s : Time, (1/2 : ℝ) ≤ s.val → ‖q.2 s-q.2 1‖ ≤ 20}
    simpa only [← ofPred_forall] using isClosed_iInter fun s : Time => isClosed_iInter fun _ : (1/2 : ℝ) ≤ s.val =>
      isClosed_le (by fun_prop : Continuous (fun q : R3 × Path => ‖q.2 s-q.2 1‖)) continuous_const
  refine IsClosed.inter ?_ ?_
  · change IsClosed {q : R3 × Path | ∀ k ∈ Finset.Ico (halfMesh p) (2*halfMesh p), oscillation p q.2 k ≤ D p ^ (1/12 : ℝ)}
    simpa only [← ofPred_forall, Function.comp_def] using isClosed_iInter fun k : ℕ => isClosed_iInter fun _ : k ∈ Finset.Ico (halfMesh p) (2*halfMesh p) =>
      isClosed_le ((continuous_oscillation p k).comp continuous_snd) (continuous_const (y := D p ^ (1/12 : ℝ)))
  refine IsClosed.inter ?_ ?_
  · exact isClosed_le
      ((continuous_finset_sum _ fun k _ =>
        (continuous_const.add ((continuous_oscillation p k).comp continuous_snd)).pow 3).div_const _) continuous_const
  · exact isClosed_le ((continuous_diameterOn (lastWindow p)).comp continuous_snd) continuous_const

theorem continuous_minusExtension : Continuous minusExtension := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : Path × Time => q.1 (leftTime q.2))
  unfold leftTime
  fun_prop

theorem continuous_plusExtension : Continuous plusExtension := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : Path × Time => q.1 (rightTime q.2))
  unfold rightTime
  fun_prop

theorem clearance_open (A : Set Time) (hA : IsCompact A) (r : ℝ) :
    IsOpen {q : Path × Path | ∀ s ∈ A, r < dist (q.1 s) (q.2 s)} := by
  let F (q : Path × Path) : C(Time, ℝ) :=
    ⟨fun s => dist (q.1 s) (q.2 s), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : (Path × Path) × Time => dist (q.1.1 q.2) (q.1.2 q.2))
    fun_prop
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hA isOpen_Ioi).preimage hF

end SFLean.Full.W.LNX044
