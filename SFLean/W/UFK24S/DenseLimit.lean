module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace SFLean.Full.W.UFK24S

theorem weak_tendsto_of_dense
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (J : E →L[ℂ] F) (hJ : ∀ x, ‖J x‖ ≤ ‖x‖)
    (A : ℕ → E →L[ℂ] F) (hA : ∀ n x, ‖A n x‖ ≤ ‖x‖)
    (B : E →L[ℂ] F) (D : Set E) (hD : Dense D)
    (h : ∀ f ∈ D, ∀ g ∈ D,
      Tendsto (fun n => inner ℂ (J g) (A n f)) atTop (𝓝 (inner ℂ (J g) (B f)))) :
    ∀ f g, Tendsto (fun n => inner ℂ (J g) (A n f)) atTop
      (𝓝 (inner ℂ (J g) (B f))) := by
  have hg : ∀ f ∈ D, ∀ g,
      Tendsto (fun n => inner ℂ (J g) (A n f)) atTop (𝓝 (inner ℂ (J g) (B f))) := by
    intro f hf
    have hlip (n : ℕ) : LipschitzWith ‖f‖₊ (fun g => inner ℂ (J g) (A n f)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, ← inner_sub_left, ← map_sub, dist_eq_norm]
      exact (norm_inner_le_norm _ _).trans (by
        simpa only [coe_nnnorm, mul_comm] using
          mul_le_mul (hJ (x-y)) (hA n f) (norm_nonneg _) (norm_nonneg _))
    have hc : IsClosed {g : E | Tendsto (fun n => inner ℂ (J g) (A n f)) atTop
        (𝓝 (inner ℂ (J g) (B f)))} :=
      (LipschitzWith.uniformEquicontinuous _ ‖f‖₊ hlip).equicontinuous.isClosed_setOfPred_tendsto
        ((J.continuous).inner continuous_const)
    exact fun g => hc.closure_subset_iff.mpr (h f hf) (hD g)
  intro f g
  have hlip (n : ℕ) : LipschitzWith ‖g‖₊ (fun f => inner ℂ (J g) (A n f)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← inner_sub_right, ← map_sub, dist_eq_norm]
    exact (norm_inner_le_norm _ _).trans (by
      simpa only [coe_nnnorm] using
        mul_le_mul (hJ g) (hA n (x-y)) (norm_nonneg _) (norm_nonneg _))
  have hc : IsClosed {f : E | Tendsto (fun n => inner ℂ (J g) (A n f)) atTop
      (𝓝 (inner ℂ (J g) (B f)))} :=
    (LipschitzWith.uniformEquicontinuous _ ‖g‖₊ hlip).equicontinuous.isClosed_setOfPred_tendsto
      (continuous_const.inner B.continuous)
  exact hc.closure_subset_iff.mpr (fun f hf => hg f hf g) (hD f)

end SFLean.Full.W.UFK24S
