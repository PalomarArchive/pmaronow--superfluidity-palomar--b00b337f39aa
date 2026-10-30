module

public import SFLean.W.RESID329.Products
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Topology.Bases

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Classical MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.RESID329

open SFLean.Full.Thermal.Energy

theorem countable_zero_nonzero_deriv (f : ℝ → ℝ) :
    {x | f x = 0 ∧ deriv f x ≠ 0}.Countable := by
  let s : Set ℝ := {x | f x = 0 ∧ deriv f x ≠ 0}
  have h (x : ℝ) (hx : x ∈ s) : {x} ∈ 𝓝[s] x := by
    have he : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 :=
      (differentiableAt_of_deriv_ne_zero hx.2).hasDerivAt.eventually_ne hx.2
    change ∀ᶠ y in 𝓝[s] x, y ∈ ({x} : Set ℝ)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_nhdsWithin_iff.mp he] with y hy hys
    by_contra hyx
    exact (hy hyx) hys.1
  obtain ⟨t, _, htc, hst⟩ := TopologicalSpace.countable_cover_nhdsWithin h
  exact htc.mono (by simpa using hst)

theorem ae_deriv_zero_on_zero (f : ℝ → ℝ) :
    ∀ᵐ x ∂realLaw, f x = 0 → deriv f x = 0 := by
  let : realLaw.IsAddHaarMeasure := by unfold realLaw; infer_instance
  apply ae_iff.mpr
  simpa only [not_imp] using (countable_zero_nonzero_deriv f).measure_zero realLaw

theorem ae_fderiv_coordinate_zero_on_zero {f : Point → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (c : Fin 3) :
    ∀ᵐ x ∂euclideanLaw, f x = 0 → fderiv ℝ f x (Pi.single c 1) = 0 := by
  let : realLaw.IsAddHaarMeasure := by unfold realLaw; infer_instance
  let : euclideanLaw.IsAddHaarMeasure := by unfold euclideanLaw; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) c
  let line : (Fin 2 → ℝ) → ℝ → ℝ := fun z t => f (c.insertNth t z)
  have hline : Continuous line.uncurry := by
    apply hf.continuous.comp
    apply continuous_pi
    refine c.forall_iff_succAbove.mpr ⟨?_, ?_⟩
    · simpa [Function.uncurry] using
        (continuous_snd : Continuous (fun p : (Fin 2 → ℝ) × ℝ => p.2))
    · intro b
      simp only [Fin.insertNth_apply_succAbove]
      convert! (continuous_apply b).comp
        (continuous_fst : Continuous (fun p : (Fin 2 → ℝ) × ℝ => p.1)) using 1
  have hm : MeasurableSet {p : (Fin 2 → ℝ) × ℝ |
      line p.1 p.2 = 0 → deriv (line p.1) p.2 = 0} := by
    convert (hline.measurable (measurableSet_singleton 0)).compl.union
      ((measurable_deriv_with_param hline) (measurableSet_singleton 0)) using 1
    ext p
    simp [imp_iff_not_or, Function.uncurry]
  have hl : ∀ᵐ p ∂(Measure.pi (fun _ : Fin 2 => realLaw)).prod realLaw,
      line p.1 p.2 = 0 → deriv (line p.1) p.2 = 0 :=
    (Measure.ae_prod_iff_ae_ae hm).mpr
      (Eventually.of_forall fun z => ae_deriv_zero_on_zero (line z))
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => realLaw) c
  have hnative : ∀ᵐ x ∂euclideanLaw,
      line (e x).2 (e x).1 = 0 → deriv (line (e x).2) (e x).1 = 0 :=
    hp.quasiMeasurePreserving.ae (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hl)
  filter_upwards [hnative, hf.ae_differentiableAt (μ := euclideanLaw)] with x hx hdiff hx0
  have he : c.insertNth (e x).1 (e x).2 = x := e.symm_apply_apply x
  have hupdate : line (e x).2 = fun t => f (Function.update x c t) := by
    funext t
    dsimp only [line]
    conv_rhs => rw [← he, Fin.update_insertNth]
  have hder : deriv (line (e x).2) (x c) = fderiv ℝ f x (Pi.single c 1) := by
    rw [hupdate]
    have hdiff' : DifferentiableAt ℝ f (Function.update x c (x c)) := by
      simpa only [Function.update_eq_self] using hdiff
    have hcomp := hdiff'.hasFDerivAt.comp_hasDerivAt (x c) (hasDerivAt_update x c (x c))
    convert hcomp.deriv using 1 <;> simp [Function.comp_def, Function.update_eq_self]
  have hz := hx (by simpa only [line, he] using hx0)
  change deriv (line (e x).2) (x c) = 0 at hz
  rwa [hder] at hz

theorem ae_fderiv_zero_on_zero {f : Point → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) :
    ∀ᵐ x ∂euclideanLaw, f x = 0 → fderiv ℝ f x = 0 := by
  filter_upwards [ae_all_iff.mpr (ae_fderiv_coordinate_zero_on_zero hf)] with x hx hx0
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = ∑ c : Fin 3, (v c) • Pi.single c (1 : ℝ) := by
    ext c
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul, hx _ hx0, smul_zero, Finset.sum_const_zero,
    zero_apply]

end SFLean.Full.W.RESID329
