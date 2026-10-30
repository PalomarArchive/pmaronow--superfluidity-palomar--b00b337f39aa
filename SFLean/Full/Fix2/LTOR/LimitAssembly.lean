module

public import SFLean.Full.Fix2.LTOR.Targets
public import SFLean.Full.Fix2.LTOR.Parameters
public import SFLean.Full.Torus.LimitAssembly
public import SFLean.Full.Fix2.LTOR.Spatial
public import SFLean.Full.Fix2.LTOR.PhysicalAssembly

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Fix2.LTOR
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem assemble_headlines_v2 (sc : SFLean.Skeleton.Spatial)
    (hparameters : ParameterSelectionStatementV2 sc) (hscaled : ScaledTheoremStatementV2)
    (hcfg : ScaledNonemptyStatement) (hdilation : DilationStatement)
    (hpc : PollockCeperleyStatement) (hnorm : NormalizedVarianceIdentityStatement)
    (hweak : WeakVarianceTransferConclusion) : HeadlineStatementV2 sc := by
  intro hsc hsupply
  obtain ⟨c,hcsc,hc⟩ := hparameters hsc hsupply
  obtain ⟨hc0,hc1⟩ := choice_constants_positive c hc.1
  have hu := assemble_uniform_v2 hscaled hcfg hdilation c hc
  rw [hcsc] at hu
  have he := assemble_eventual sc.α0 (c0 c) (c1 c) hsc.1.1 hu
  have hgap := choice_dilution_gap c hc.1
  rw [hcsc] at hgap
  exact ⟨c0 c,hc0,c1 c,hc1,hgap,hu,he,assemble_main hpc _ _ _ he,
    assemble_covariance_lower hnorm hweak _ _ _ he⟩

end SFLean.Full.Fix2.LTOR
