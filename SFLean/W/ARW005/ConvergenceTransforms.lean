module

public import SFLean.Full.Area.AlgebraNodes
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace SFLean.Full.W.ARW005
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem exists_tendsto_smul_iff (u : ℕ → R3) {c : ℝ} (hc : c ≠ 0) :
    (∃ v, Tendsto (fun m => c • u m) atTop (𝓝 v)) ↔
      ∃ v, Tendsto u atTop (𝓝 v) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨c⁻¹ • v, ?_⟩
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hv.const_smul c⁻¹
  · rintro ⟨v, hv⟩
    exact ⟨c • v, hv.const_smul c⟩

theorem exists_tendsto_orthogonal_iff (u : ℕ → R3) (Q : Orthogonal) :
    (∃ v, Tendsto (fun m => Q (u m)) atTop (𝓝 v)) ↔
      ∃ v, Tendsto u atTop (𝓝 v) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨Q.symm v, ?_⟩
    simpa only [Function.comp_def, Q.symm_apply_apply] using
      (Q.symm.continuous.tendsto v).comp hv
  · rintro ⟨v, hv⟩
    exact ⟨Q v, (Q.continuous.tendsto v).comp hv⟩

theorem exists_tendsto_neg_iff (u : ℕ → R3) :
    (∃ v, Tendsto (fun m => -u m) atTop (𝓝 v)) ↔
      ∃ v, Tendsto u atTop (𝓝 v) := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨-v, by simpa only [neg_neg] using hv.neg⟩
  · rintro ⟨v, hv⟩
    exact ⟨-v, hv.neg⟩

theorem ConvergenceTransformsStatement_holds :
    SFLean.Full.Area.ConvergenceTransformsStatement := by
  intro htrans hsim hrot hrev hdyad
  obtain ⟨hs, hr, hv⟩ := htrans hsim hrot hrev hdyad
  refine ⟨?_, ?_, ?_⟩
  · intro a v c x hc
    simp only [converges, hs]
    exact exists_tendsto_smul_iff (fun m => singleLeftSum m a x) (pow_ne_zero 2 hc)
  · intro a Q x
    have hdet : determinant Q ≠ 0 := Q.toLinearEquiv.isUnit_det'.ne_zero
    simp only [converges, hr]
    exact (exists_tendsto_smul_iff (fun m => Q (singleLeftSum m a x)) hdet).trans
      (exists_tendsto_orthogonal_iff (fun m => singleLeftSum m a x) Q)
  · intro a x
    simp only [converges, hv]
    exact exists_tendsto_neg_iff (fun m => singleLeftSum m a x)

end SFLean.Full.W.ARW005
