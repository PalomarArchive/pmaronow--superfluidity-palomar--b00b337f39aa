module

public import SFLean.W.FRONT04.HalfKernelRows
public import SFLean.W.RESID415S.SpectralOrder

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.FRONT04S
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL69
open SFLean.Full.Contrib.RESID415S

/-- The supplied labelled kernel is nonnegative on its named product law.
The native maximum principle gives positive spectral pairings, and L2 kernel
separation transfers this order to the supplied representative. -/
theorem labelled_kernel_nonnegative
    (g : Geometry) (hg : geometryValid g) (h : HeatKernelData g)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h)
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ)
    (hr : 0 < r) (hj : 0 < j) (hW : boundedField W) (ht : 0 < t)
    (hne : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      0 ≤ h.labelled r j W t X Y := by
  let := SFLean.Full.W.THW079.configLaw_sigmaFinite g j
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hL2 := SFLean.Full.W.RESID4.labelled_kernel_memLp_of_trace
    SFLean.Full.W.RESID4.RESID330_LabelledHeatTraceSummabilityStatement_holds
    g hg h hres r j W t hr hj hW ht hne
  obtain ⟨a, v, ha, hdiv, hon, hc, _, hv, hkernel⟩ :=
    (hres.2 r j W hr hj hW).2.2 hne
  have hm : Measurable (Function.uncurry
      (fun X Y : Config j => (h.labelled r j W t X Y : ℂ))) :=
    Complex.measurable_ofReal.comp ((hres.2 r j W hr hj hW).1 t ht)
  have hpos : ∀ᵐ Z ∂(configLaw g j).prod (configLaw g j),
      Nonnegative (h.labelled r j W t Z.1 Z.2 : ℂ) := by
    apply SFLean.Full.W.RESID415S.kernel_nonnegative_of_pairings hm hL2
    intro u w hu hw
    rw [(hkernel t ht u w).2.2]
    exact SFLean.Full.W.RESID415S.heat_pairing_nonnegative_of_maximum
      SFLean.Full.W.RESID415S.NativeWeakMaximumStatement_holds
      hg hr hj hW ⟨ha, hdiv, hon, hc, hv⟩ ht u w hu hw
  filter_upwards [Measure.ae_ae_of_ae_prod hpos] with X hX
  filter_upwards [hX] with Y hY
  exact hY.2

/-- The remaining order obligation in the earlier row reduction is proved. -/
theorem HalfKernelNonnegativityStatement_holds :
    SFLean.Full.Contrib.FRONT04.HalfKernelNonnegativityStatement := by
  intro p hp h hres n W hW hne
  exact labelled_kernel_nonnegative p.geometry hp.1 h hres
    (radius p) (n+1) W (p.T⁻¹/2)
    (div_pos hp.2.2.1 hp.2.2.2.2) (by omega) hW
    (half_pos (inv_pos.mpr hp.2.2.2.1)) hne

/-- L2 half rows, real symmetry, nonnegativity, and old-label covariance. -/
theorem HalfKernelRowsStatement_holds :
    SFLean.Full.Contrib.CCAL69.HalfKernelRowsStatement :=
  SFLean.Full.W.FRONT04.HalfKernelRowsStatement_of_nonnegativity
    HalfKernelNonnegativityStatement_holds

end SFLean.Full.W.FRONT04S
