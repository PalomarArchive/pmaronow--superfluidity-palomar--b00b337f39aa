module

public import SFLean.W.CFIX02.Ambient

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFIX02
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib

theorem ContainerKernelStatementV3_holds : CFIX.ContainerKernelStatementV3 := by
  intro _hJ hFK U hg
  have hU : IsOpen U := by
    simpa only [preimage_preimage, Function.comp_def,
      ContinuousLinearEquiv.apply_symm_apply, preimage_id'] using
      hg.1.1.preimage CCAL.pointEquiv.symm.continuous
  refine ⟨CCAL67.containerHeat U, ⟨?_, ?_⟩, CCAL67.containerHeat_positive U hU⟩
  · intro r W t _hr _hW _ht X Y
    exact CCAL67.containerHeat_vacuum U r W t X Y
  · intro r j W hr hj hW
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      exact (CCAL67.containerHeat_positive U hU r j W t hr hW ht).1
    · intro hn t _ht
      exact Eventually.of_forall fun X => Eventually.of_forall fun Y =>
        CCAL67.containerHeat_empty U r j hj hn W t X Y
    · intro hn
      obtain ⟨E, v, hmono, hlim, hv, hc, hm, he, hsum⟩ :=
        CCAL67.labelled_spectrum (CCAL.pointEquiv ⁻¹' U) hg r j hj W hW hn
      refine ⟨E, v, hmono, hlim, hv, hc, hm, he, ?_⟩
      intro t ht u w
      have hk := rawKernel_ambient_pairing hFK U hU hg r j hj W hW hn t ht u w
      have hrep : (CCAL67.containerHeat U).labelled r j W t =
          CCAL67.rawKernel U r j W t := by
        simp only [CCAL67.containerHeat, ite_eq_right (Nat.ne_of_gt hj), ite_eq_left hn]
      rw [hrep]
      exact ⟨CCAL67.rawKernel_pair_integrable U hU hg r j W hW t ht u w,
        (hsum t ht u w).summable, hk.trans (hsum t ht u w).tsum_eq.symm⟩

end SFLean.Full.W.CFIX02
