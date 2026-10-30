module

public import SFLean.Full.Contrib.CCAL69.TraceData
public import SFLean.W.RESID4.Trace
public import SFLean.W.RESID4.Rows
public import SFLean.W.RESID328.Rows

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT06
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL69

theorem ProjectedRowActionStatement_holds :
    SFLean.Full.Contrib.CCAL69.ProjectedRowActionStatement := by
  intro p hp h hres n W hW E v hd
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹ / 2 := div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)
  have hunit : ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1 := by
    refine ⟨v 0, ?_, ?_⟩
    · exact (hd.1 0).1
    · exact hd.2.2.1.norm_eq_one 0
  letI := SFLean.Full.W.THW079.configLaw_sigmaFinite p.geometry (n+1)
  have hproduct := SFLean.Full.W.RESID4.labelled_kernel_memLp_of_trace
    SFLean.Full.W.RESID4.RESID330_LabelledHeatTraceSummabilityStatement_holds
    p.geometry hp.1 h hres (radius p) (n+1) W (p.T⁻¹ / 2) hr (Nat.succ_pos n) hW ht hunit
  have hrows : ∀ᵐ X ∂configLaw p.geometry (n+1),
      MemLp (fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹ / 2) X Y : ℂ)) 2
        (configLaw p.geometry (n+1)) :=
    SFLean.Full.W.SDX025.kernel_slices_memLp hproduct
  have hraw : ∀ᵐ X ∂configLaw p.geometry (n+1),
      (rawRow p h n W X : Config (n+1) → ℂ) =ᵐ[configLaw p.geometry (n+1)]
        fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹ / 2) X Y : ℂ) := by
    exact SFLean.Full.W.RESID328.rawHalfRow_ae hrows
  have hrowCarrier := SFLean.Full.W.RESID328.labelled_row_carrier
    hp.1 hres hr (Nat.succ_pos n) ht hW hunit (rawRow p h n W) hraw
  refine ⟨?_, ?_⟩
  · filter_upwards [hrowCarrier] with X hX
    exact SFLean.Full.W.RESID328.oldProjection_carrier hX
  · intro k
    have hweak := SFLean.Full.W.RESID328.distinguished_weak_labelled hW
      (hd.1 k) (hd.2.2.2.2 k)
    have hact := SFLean.Full.W.RESID328.labelled_row_weak_action
      hres hr (Nat.succ_pos n) ht hW (rawRow p h n W) hraw
      (hd.1 k).1 (hd.2.2.1.norm_eq_one k) hweak
    have hprojfix : SFLean.Full.W.CCAL69.oldProjection p.geometry n (v k).1 = (v k).1 := by
      apply SFLean.Full.W.CCAL69.oldProjection_eq_self
      intro π
      apply Lp.ext
      filter_upwards [SFLean.Full.W.CCAL69.oldPullback_ae p.geometry π (v k).1,
        (hd.1 k).2 π] with X hpull hsym
      rw [hpull, SFLean.Full.W.CCAL69.oldConfig_eq]
      exact hsym
    filter_upwards [hact] with X hX
    change inner ℂ (SFLean.Full.W.CCAL69.oldProjection p.geometry n
      (rawRow p h n W X)) (v k).1 = _
    rw [SFLean.Full.W.CCAL69.oldProjection_inner, hprojfix]
    exact hX

end SFLean.Full.W.FRONT06
