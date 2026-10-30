module

public import SFLean.W.RESID4.KernelSeries
public import SFLean.W.RESID4.NativeAdapters
public import SFLean.W.RESID324.Rows
public import SFLean.W.RESID326.HalfSquare
public import SFLean.W.RESID327.HalfRows
public import SFLean.W.RESID328.Rows

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID4
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID4

/-- The repaired resolution and trace convergence determine the full labelled
kernel in L2, at every positive time and every positive particle count. -/
theorem labelled_kernel_memLp_of_trace
    (hs : SFLean.Full.Contrib.RESID330.LabelledHeatTraceSummabilityStatement)
    (g : Geometry) (hg : geometryValid g) (h : HeatKernelData g)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h)
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ)
    (hr : 0 < r) (hj : 0 < j) (hW : boundedField W) (ht : 0 < t)
    (hne : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) :
    MemLp (fun z : Config j × Config j => (h.labelled r j W t z.1 z.2 : ℂ))
      2 ((configLaw g j).prod (configLaw g j)) := by
  let := THW079.configLaw_sigmaFinite g j
  obtain ⟨a, v, ha, hdiv, hon, hc, _, hv, hkernel⟩ :=
    (hres.2 r j W hr hj hW).2.2 hne
  have htrace := hs g hg r j W hr hj hW a v ⟨ha, hdiv, hon, hc, hv⟩ t ht
  have hspec := RESID330.spectralHeatKernel_pairing a v hon t htrace
  have he := kernel_eq_of_absolute_pairings (configLaw g j)
    (fun z : Config j × Config j => (h.labelled r j W t z.1 z.2 : ℂ))
    (fun z => SFLean.Full.Contrib.RESID330.spectralHeatKernel a v t z.1 z.2)
    (Complex.measurable_ofReal.comp ((hres.2 r j W hr hj hW).1 t ht))
    (RESID330.spectralHeatKernel_measurable a v t)
    (fun u w => (hkernel t ht u w).1) (fun u w => (hspec u w).1)
    (fun u w => (hkernel t ht u w).2.2.trans (hspec u w).2.symm)
  exact (spectralHeatKernel_memLp a v hon t htrace).ae_eq he.symm

theorem RESID324_LabelledRowL2Statement_of_ContainerHeatTraceStatement
    (htrace : ContainerHeatTraceStatement) :
    SFLean.Full.Contrib.RESID324.LabelledRowL2Statement := by
  intro g hg h hres _hpos r j W t hr hj hW ht hne
  let := THW079.configLaw_sigmaFinite g j
  exact SDX025.kernel_slices_memLp
    (labelled_kernel_memLp_of_trace
      (LabelledHeatTraceSummabilityStatement_of_ContainerHeatTraceStatement htrace)
      g hg h hres r j W t hr (by omega) hW ht hne)

theorem RESID326_LabelledRowSquareStatement_of_ContainerHeatTraceStatement
    (htrace : ContainerHeatTraceStatement) :
    SFLean.Full.Contrib.RESID326.LabelledRowSquareStatement :=
  RESID324_LabelledRowL2Statement_of_ContainerHeatTraceStatement htrace

theorem RESID328_LabelledHalfRowMemLpStatement_of_ContainerHeatTraceStatement
    (htrace : ContainerHeatTraceStatement) :
    SFLean.Full.Contrib.RESID328.LabelledHalfRowMemLpStatement := by
  intro _htr p hp h hres hpos n hn W hW hne
  exact RESID324_LabelledRowL2Statement_of_ContainerHeatTraceStatement htrace
    p.geometry hp.1 h hres hpos (radius p) (n+1) W (p.T⁻¹/2)
    (div_pos hp.2.2.1 hp.2.2.2.2) (by omega) hW
    (half_pos (inv_pos.mpr hp.2.2.2.1)) hne

theorem RESID327_LabelledKernelSquareStatement_of_ContainerHeatTraceStatement
    (htrace : ContainerHeatTraceStatement) :
    SFLean.Full.Contrib.RESID327.LabelledKernelSquareStatement := by
  intro _htr p hp h hres _hpos n hn W hW hne
  exact labelled_kernel_memLp_of_trace
    (LabelledHeatTraceSummabilityStatement_of_ContainerHeatTraceStatement htrace)
    p.geometry hp.1 h hres (radius p) (n+1) W (p.T⁻¹/2)
    (div_pos hp.2.2.1 hp.2.2.2.2) (by omega) hW
    (half_pos (inv_pos.mpr hp.2.2.2.1)) hne

theorem RESID326_LabelledColumnBalanceStatement_of_heatHubs
    (htrace : ContainerHeatTraceStatement) (hperm : SpectralPermutationStatement) :
    SFLean.Full.Contrib.RESID326.LabelledColumnBalanceStatement := by
  intro g hg h hres _hpos r j W s hr hj hW ht hne
  have hk := labelled_kernel_memLp_of_trace
    (LabelledHeatTraceSummabilityStatement_of_ContainerHeatTraceStatement htrace)
    g hg h hres r j W s hr (by omega) hW ht hne
  obtain ⟨a, v, ha, hdiv, hon, hc, _, hv, hkernel⟩ :=
    (hres.2 r j W hr (by omega) hW).2.2 hne
  have hpair (u w : Scalar g j) := (hkernel s ht u w).2.2
  have hsym := RESID327.kernel_symmetry_of_heatPairings g j
    (h.labelled r j W s) a v s hk hpair
  have hcov := RESID327.kernel_covariance_of_heatPairings g j
    (h.labelled r j W s) a v s hk hpair
    (hperm g hg r j W hr (by omega) hW a v ⟨ha, hdiv, hon, hc, hv⟩ s ht)
  apply RESID326.columnBalance_of_symmetry_covariance
  · filter_upwards [hsym] with X hX
    filter_upwards [hX] with Y hY
    exact Complex.ofReal_injective hY
  · intro π
    filter_upwards [hcov π] with X hX
    filter_upwards [hX] with Y hY
    exact Complex.ofReal_injective hY

theorem BoseRowRegularityStatement_of_ContainerHeatTraceStatement
    (htrace : ContainerHeatTraceStatement) :
    SFLean.Full.Contrib.RESID221.BoseRowRegularityStatement :=
  RESID324.BoseRowRegularityStatement_of_labelledRowL2
    (RESID324_LabelledRowL2Statement_of_ContainerHeatTraceStatement htrace)

theorem DistinguishedHalfRowActionStatement_of_ContainerHeatTraceStatement
    (htrace : ContainerHeatTraceStatement) :
    SFLean.Full.Contrib.RESID222.DistinguishedHalfRowActionStatement :=
  RESID328.DistinguishedHalfRowActionStatement_of_residuals
    (RESID328_LabelledHalfRowMemLpStatement_of_ContainerHeatTraceStatement htrace)

theorem LabelledHalfRowsStatement_of_heatHubs
    (htrace : ContainerHeatTraceStatement) (hperm : SpectralPermutationStatement) :
    SFLean.Full.Contrib.RESID222.LabelledHalfRowsStatement :=
  RESID327.LabelledHalfRowsStatement_of_residuals
    (RESID327_LabelledKernelSquareStatement_of_ContainerHeatTraceStatement htrace) hperm

theorem PermutationHalfSquareStatement_of_heatHubs
    (htrace : ContainerHeatTraceStatement) (hperm : SpectralPermutationStatement) :
    SFLean.Full.Contrib.RESID221.PermutationHalfSquareStatement :=
  RESID326.PermutationHalfSquareStatement_of_residuals
    (RESID326_LabelledRowSquareStatement_of_ContainerHeatTraceStatement htrace)
    (RESID326_LabelledColumnBalanceStatement_of_heatHubs htrace hperm)

end SFLean.Full.W.RESID4
