module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SFLean.Full.W.FRONT08S

/-- Guarded row identities pass to L2 limits without any measurability of the
kernel or any assertion that its rows belong to L2. -/
theorem guardedRowAction_isClosed {X E : Type*} [MeasurableSpace X]
    [TopologicalSpace E] [FirstCountableTopology E]
    (μ : Measure X) (K : X → X → ℂ) (J T : E → Lp ℂ 2 μ)
    (hJ : Continuous J) (hT : Continuous T) :
    IsClosed {f : E | ∀ᵐ x ∂μ, ∀ hr : MemLp (K x) 2 μ,
      inner ℂ (hr.toLp (K x)) (J f) = T f x} := by
  apply IsSeqClosed.isClosed
  intro f f₀ hf ht
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((hT.tendsto f₀).comp ht)).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hf, hae] with x hx htx
  intro hr
  have hi := (tendsto_const_nhds (x := hr.toLp (K x))).inner (𝕜 := ℂ)
    ((hJ.tendsto f₀).comp (ht.comp hns.tendsto_atTop))
  have hi' : Tendsto (fun n => T (f (ns n)) x) atTop
      (𝓝 (inner ℂ (hr.toLp (K x)) (J f₀))) :=
    hi.congr' (Eventually.of_forall fun n => hx (ns n) hr)
  exact tendsto_nhds_unique hi' htx

end SFLean.Full.W.FRONT08S
