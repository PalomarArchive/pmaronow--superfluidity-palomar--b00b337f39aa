module

public import SFLean.W.RESID325.Action

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID325
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID221

/-- The exact coefficient identity for every L2 representative of the Bose row. -/
theorem BoseRowEigenvectorStatement_holds :
    SFLean.Full.Contrib.RESID221.BoseRowEigenvectorStatement := by
  intro g _ h hres _ r j W t hr hj hW ht a v hv
  by_cases hz : v.1 = 0
  · have hzero : (fun X => v.1 X) =ᵐ[configLaw g j] 0 := by
      rw [hz]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [hzero] with X hX
    intro hrow
    calc
      inner ℂ (hrow.toLp (boseKernel g h r j W t X)) v.1 = 0 := by
        rw [hz, inner_zero_right]
      _ = (Real.exp (-t * a) : ℂ) * v.1 X := by rw [hX]; simp
  · have hne : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1 := by
      have hn : ‖v.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      let c : ℂ := (‖v.1‖⁻¹ : ℝ)
      refine ⟨c • v, (THW005.domainSubmodule g r j univ false).smul_mem c
        (bosonicDomain_subset_labelled g r j univ hv.1), ?_⟩
      change ‖c • v.1‖ = 1
      rw [norm_smul]
      simp only [c, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
    filter_upwards [labelled_eigenvector_action h hres hr (by omega) hW ht hv hne]
      with X hX
    intro hrow
    calc
      _ = ∫ Y, boseKernel g h r j W t X Y * v.1 Y ∂configLaw g j := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hrow.coeFn_toLp] with Y hY
        simp only [hY, RCLike.inner_apply', starRingEnd_apply]
        congr 1
        simp [boseKernel]
      _ = ∫ Y, (h.labelled r j W t X Y : ℂ) * v.1 Y ∂configLaw g j :=
        bose_integral_eq_labelled h hv.1 X hX.1
      _ = _ := hX.2

end SFLean.Full.W.RESID325
