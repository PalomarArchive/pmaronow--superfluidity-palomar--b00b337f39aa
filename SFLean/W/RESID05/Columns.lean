module

public import SFLean.W.RESID05.Weighted

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID05

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.RESID05

theorem ae_eq_prod_of_sections {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SigmaFinite ν] {f g : A × B → ℂ}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hg : Measurable g)
    (he : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, f (a, b) = g (a, b)) :
    f =ᵐ[μ.prod ν] g := by
  have hmk := Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have hsections : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, hf.mk f (a, b) = g (a, b) := by
    filter_upwards [he, hmk] with a ha hma
    filter_upwards [ha, hma] with b hb hmb
    exact hmb.symm.trans hb
  have hmeas : Measurable (hf.mk f) := hf.stronglyMeasurable_mk.measurable
  exact hf.ae_eq_mk.trans
    ((Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hmeas hg)).mpr hsections)

theorem HalfKernelColumnsStatement_of_residuals
    (hs : GibbsRootJetSummabilityStatement)
    (hm : NormalizedColumnMeasurabilityStatement) :
    SFLean.Full.Contrib.ACAL44.HalfKernelColumnsStatement := by
  intro p d hp hd hhalf F hF hsym hfinite hb hi hpos
  have hsum := hs p d hp hd
  let μ := configLaw p.geometry p.N
  let : SigmaFinite μ := SFLean.Full.W.THW008.configLaw_sigmaFinite _ _
  have hmcol := hm p d hp hd hhalf hsum F hF hsym hfinite hb hi hpos
  have hprod := ae_eq_prod_of_sections hmcol
    (normalizedKernel_stronglyMeasurable p d F hF hpos).measurable
    (normalizedColumn_scalar_ae p d hd hsum F hpos)
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hprod
  refine ⟨normalizedColumn p d F hpos, normalizedColumn_memLp p d hd hsum F hF hb hpos,
    hmcol, normalizedColumn_ae_mem_formDomain p d hd hsum F hpos,
    normalizedColumn_mass p d hd hsum F hF hb hpos, ?_⟩
  exact Measure.ae_ae_of_ae_prod hswap

end SFLean.Full.W.RESID05
