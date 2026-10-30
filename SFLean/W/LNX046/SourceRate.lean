module

public import SFLean.Full.NCRI.LocalNodes
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LNX046
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurable_pathOf (p : Parameters) (i : Row p) :
    Measurable (fun z : Marked p => pathOf p z.1 i) := by
  have h : Continuous (fun z : ConfigurationPath p.N => particle z i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ConfigurationPath p.N × Time => z.1 z.2 i)
    fun_prop
  exact h.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))

theorem weighted_integral_of_disintegration
    {X E P : Type*} [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace P]
    (μ : Measure X) (key : X → E) (path : X → P)
    (κ : ProbabilityTheory.Kernel E P) [ProbabilityTheory.IsSFiniteKernel κ]
    (hk : Measurable key) (hp : Measurable path)
    (hd : μ.map (fun x => (key x, path x)) = (μ.map key).compProd κ)
    (g : E → ℝ≥0∞) (f : P → ℝ≥0∞) (hg : Measurable g) (hf : Measurable f) :
    (∫⁻ x, g (key x)*f (path x) ∂μ) =
      ∫⁻ e, g e*(∫⁻ w, f w ∂κ e) ∂μ.map key := by
  have hgf : Measurable (fun z : E × P => g z.1 * f z.2) :=
    (hg.comp measurable_fst).mul (hf.comp measurable_snd)
  by_cases hs : SFinite (μ.map key)
  · let := hs
    rw [← lintegral_map hgf (hk.prodMk hp), hd,
      Measure.lintegral_compProd hgf]
    exact lintegral_congr fun e => lintegral_const_mul (g e) hf
  · have hz : μ = 0 := (Measure.map_eq_zero_iff (hk.prodMk hp).aemeasurable).mp
      (hd.trans (Measure.compProd_of_not_sfinite _ _ hs))
    simp [hz]

theorem source_rate_identity_of_disintegration (hd : SourceRowDisintegrationStatement) :
    SourceRateIdentityStatement := by
  intro p hs hc i g f hg hf
  obtain ⟨_, hκ, hk, hdis⟩ := hd p hs hc i
  let := hκ
  exact weighted_integral_of_disintegration _ _ _ _ hk (measurable_pathOf p i)
    hdis g f hg hf

end SFLean.Full.W.LNX046
