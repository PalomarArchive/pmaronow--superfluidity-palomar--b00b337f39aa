module

public import SFLean.W.CCAL69.Empty
public import SFLean.W.CCAL69.HalfKernelTrace
public import SFLean.W.CCAL69.SpectralTrace

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL69
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.CCAL69

theorem DistinguishedTraceStatement_of_residuals
    (hspectrum : OldLabelSpectrumStatement)
    (hrows : HalfKernelRowsStatement)
    (haction : ProjectedRowActionStatement) :
    SFLean.Full.Contrib.CCAL.DistinguishedTraceStatement := by
  intro p h hp hh j hj W hW
  cases j with
  | zero => omega
  | succ n =>
    have htrace : distinguishedPartition p (n+1) W =
        ENNReal.ofReal ((n.factorial : ℝ)⁻¹) *
          ∑ π : Equiv.Perm (Fin n), ∫⁻ X : Config (n+1), ENNReal.ofReal
            (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (oldConfig π X))
            ∂configLaw p.geometry (n+1) := by
      by_cases he : ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1
      · obtain ⟨E, v, hd⟩ := hspectrum p hp h hh n W hW he
        obtain ⟨hr, hs, hn, hc⟩ := hrows p hp h hh n W hW he
        obtain ⟨hm, ha⟩ := haction p hp h hh n W hW E v hd
        have hrad : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
        have ht : 0 < p.T⁻¹/2 := div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)
        have hmeas : Measurable (Function.uncurry (halfKernel p h n W)) :=
          (hh.2 (radius p) (n+1) W hrad (by omega) hW).1 (p.T⁻¹/2) ht
        exact (projected_trace_eq_partition p hp h n W E v hd hm ha).symm.trans
          (permutation_trace_eq_projected_norm p h n W hmeas hr hs hn hc).symm
      · exact distinguished_trace_of_empty p hp h hh n W hW he
    simp only [SFLean.Full.W.ARM.fixNew_eq]
    exact htrace

end SFLean.Full.W.CCAL69
