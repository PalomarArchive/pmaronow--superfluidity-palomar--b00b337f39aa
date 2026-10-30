module

public import SFLean.Full.Routes.Assemblies
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
Positive environment parameter window for Lemma `lem:routes-environment`.
-/

open Filter
open scoped Topology

namespace SFLean.Full.W.RTW012

open SFLean.Full.Routes

theorem ZetaWindowStatement_holds : SFLean.Full.Routes.ZetaWindowStatement := by
  intro Rc hRc c ξ hc hξ
  have hq : ContinuousAt (fun p : ℝ => qvalue Rc p c) 0 := by
    unfold qvalue
    fun_prop
  have hq_limit : Tendsto (fun p : ℝ => qvalue Rc p c)
      (nhdsWithin 0 (Set.Ici 0)) (𝓝 0) := by
    simpa [qvalue] using hq.tendsto.mono_left nhdsWithin_le_nhds
  have hq_bound := hq_limit.eventually (gt_mem_nhds (Real.exp_pos (-2)))
  have hz_bound := (zetaLimit Rc hRc c hc).eventually
    (gt_mem_nhds (show 0 < ξ / 2 by linarith))
  obtain ⟨δ, hδ, hδmem⟩ := Metric.mem_nhdsWithin_iff.mp (hq_bound.and hz_bound)
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro p hp hpδ
  have hbp : p ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ici 0 := by
    constructor
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hp]
      linarith
    · exact hp
  obtain ⟨hpq, hpζ⟩ := hδmem hbp
  exact ⟨hpq.le, zeta_nonneg Rc p c hpq.le, by linarith⟩

end SFLean.Full.W.RTW012
