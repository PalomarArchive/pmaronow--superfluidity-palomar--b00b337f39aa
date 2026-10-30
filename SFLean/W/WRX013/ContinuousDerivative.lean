module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace SFLean.Full.W.WRX013

theorem continuousMap_hasDerivAt {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : ℝ → C(K, E)) (t : ℝ) (hG : ContinuousAt G t)
    (hD : ∀ s x, HasDerivAt (fun r => F r x) (G s x) s) :
    HasDerivAt F (G t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp hG ε hε
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ ε * ‖s - t‖)).mpr
  intro x
  have hb : ∀ r ∈ Metric.ball t δ, ‖G r x - G t x‖ ≤ ε := by
    intro r hr
    exact (ContinuousMap.norm_coe_le_norm (G r - G t) x).trans
      (le_of_lt (by simpa only [dist_eq_norm] using hbound hr))
  have hd : ∀ r ∈ Metric.ball t δ,
      HasDerivWithinAt (fun r => F r x - (r - t) • G t x)
        (G r x - G t x) (Metric.ball t δ) r := by
    intro r _
    convert ((hD r x).sub
      (((hasDerivAt_id r).sub_const t).smul_const (G t x))).hasDerivWithinAt using 1
    · funext z; rfl
    · simp
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_ball t δ) (Metric.mem_ball_self hδ) hs
  simpa only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, sub_self, zero_smul,
    sub_zero, sub_right_comm] using hm

end SFLean.Full.W.WRX013
