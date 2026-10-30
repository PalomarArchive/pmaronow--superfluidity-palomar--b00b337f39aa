module

public import SFLean.Full.Surgery.KernelNodes
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

/-! Joint measurability of finite-coordinate integration with a measurable parameter. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Full.W.SGW020

/-- Joint tests can be integrated against any kernel with finite mass at each parameter. -/
theorem measurable_lintegral_pointwiseFinite
    (hn : SFLean.Full.Surgery.BoundedNormalizeStatement)
    {E P : Type} [MeasurableSpace E] [MeasurableSpace P]
    (K : Kernel E P) (hK : ∀ e, K e Set.univ ≠ ⊤)
    {f : E × P → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun e => ∫⁻ x, f (e, x) ∂K e) := by
  obtain ⟨H, hH, hEq⟩ := hn K hK
  let _ := hH
  have hm : Measurable (fun e => ∫⁻ x, f (e, x) ∂H e) :=
    hf.lintegral_kernel_prod_right'
  have hs : Measurable (fun e => max 1 (K e Set.univ)) :=
    measurable_const.max (K.measurable_coe MeasurableSet.univ)
  have heq : (fun e => ∫⁻ x, f (e, x) ∂K e) =
      fun e => max 1 (K e Set.univ) * ∫⁻ x, f (e, x) ∂H e := by
    funext e
    calc
      _ = ∫⁻ x, f (e, x) ∂(max 1 (K e Set.univ) • H e) :=
        congrArg (fun μ : Measure P => ∫⁻ x, f (e, x) ∂μ) (hEq e).2
      _ = _ := lintegral_smul_measure _ _
  rw [heq]
  exact hs.mul hm

/-- Finite-coordinate integration is jointly measurable with its exposed parameter. -/
theorem ParametricMarginalStatement_holds :
    SFLean.Full.Surgery.ParametricMarginalStatement := by
  intro hprod hn E P I _ _ _ _ K hK S f hf
  obtain ⟨H, hH⟩ := hprod hn (fun i : S => K i) (fun i e => hK i e)
  have hfin : ∀ e, H e Set.univ ≠ ⊤ := by
    intro e
    let (i : S) : IsFiniteMeasure (K i e) := ⟨lt_top_iff_ne_top.mpr (hK i e)⟩
    rw [hH e]
    exact measure_ne_top _ _
  have hm : Measurable (fun p : (E × (I → P)) × (S → P) =>
      f (p.1.1, Function.updateFinset p.1.2 S p.2)) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_updateFinset'.comp
      (measurable_fst.snd.prodMk measurable_snd)))
  have hi := measurable_lintegral_pointwiseFinite hn
    (H.comap Prod.fst measurable_fst) (fun z => hfin z.1) hm
  simpa only [Kernel.comap_apply, hH, lmarginal] using hi

end SFLean.Full.W.SGW020
