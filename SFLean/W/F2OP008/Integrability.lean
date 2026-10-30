module

public import SFLean.W.F2OP008.KernelBounds
public import SFLean.W.OPW010.Physical
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
open SFLean.Full.Operators SFLean.Full.Fix2.OP SFLean.Full.Defs

namespace SFLean.Full.W.F2OP008

theorem containerSpace_integrable (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hbounded : Bornology.IsBounded U) (f : containerSpace N U a) :
    Integrable (f : Ambient N → ℂ) (ambientLaw N) := by
  let S := containerAllowed N U a
  have hS : MeasurableSet S := (containerAllowed_isOpen N U a hU).measurableSet
  let : IsFiniteMeasure ((ambientLaw N).restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      containerAllowed_measure_lt_top N U a hbounded⟩
  have hf : Integrable (f : Ambient N → ℂ) ((ambientLaw N).restrict S) :=
    MemLp.integrable (by norm_num) ((Lp.memLp (f : ContainerL2 N)).restrict S)
  have hs := (SFLean.Full.W.OPW010.carrier_subset_physical N U a hU f.property).1
  apply ((integrable_indicator_iff hS).2 hf).congr
  filter_upwards [hs] with X hX
  by_cases hXS : X ∈ S
  · exact indicator_of_mem hXS _
  · rw [indicator_of_notMem hXS, hX hXS]

theorem containerKernel_pairing_integrable (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hbounded : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (f g : containerSpace N U a) :
    Integrable (fun z => star ((g : ContainerL2 N) z.1) * containerKernel N U a t z.1 z.2 *
      (f : ContainerL2 N) z.2) ((ambientLaw N).prod (ambientLaw N)) := by
  let : SigmaFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  have hg := containerSpace_integrable N U a hU hbounded g
  have hgs : Integrable (fun X => star ((g : ContainerL2 N) X)) (ambientLaw N) :=
    hg.norm.mono' hg.aestronglyMeasurable.star
      (Filter.Eventually.of_forall fun X => (norm_star _).le)
  have hfg := hgs.mul_prod (containerSpace_integrable N U a hU hbounded f)
  have hk := (measurable_containerKernel N U a hU t).aestronglyMeasurable
    (μ := (ambientLaw N).prod (ambientLaw N))
  have hb : ∀ᵐ z ∂((ambientLaw N).prod (ambientLaw N)),
      ‖containerKernel N U a t z.1 z.2‖ ≤ (Paths.endpointWeight N ⟨t, ht⟩ 0 0).toReal :=
    Filter.Eventually.of_forall fun z => norm_containerKernel_le N U a t ht z.1 z.2
  convert hfg.mul_bdd hk hb using 1
  funext z
  ring

end SFLean.Full.W.F2OP008
