module

public import SFLean.W.WSFK01.L2

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.WSFK01
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT
open SFLean.Full.W.WSFK

variable {N C : ℕ} {L : Length} (B : ColorGeometry (Torus L) N C)
  (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L)) (σ : Assignment N C)

theorem extendL2_coe_flatten (f : SectorSpace B σ) :
    (fun x => extendL2 B hgeometry σ f (flatten N L x)) =ᵐ[
      B.law.restrict (colorAllowed B σ)] f := by
  have h := restrictL2_coe B hgeometry σ (extendL2 B hgeometry σ f)
  rw [restrict_extendL2] at h
  exact h.symm

theorem kernelPair_transport
    (k : Contrib.BHYP.Periodic (Direction N) L →
      Contrib.BHYP.Periodic (Direction N) L → ℂ) (f g : SectorSpace B σ)
    (hi : Integrable (Contrib.BHYP.kernelPair (Contrib.BHYP.periodicLaw (Direction N) L)
      k (extendL2 B hgeometry σ f) (extendL2 B hgeometry σ g))
      ((Contrib.BHYP.periodicLaw (Direction N) L).prod
        (Contrib.BHYP.periodicLaw (Direction N) L))) :
    let μ := B.law.restrict (colorAllowed B σ)
    let k' := fun x y => k (flatten N L x) (flatten N L y)
    Integrable (Contrib.BHYP.kernelPair μ k' f g) (μ.prod μ) ∧
      (∫ z, Contrib.BHYP.kernelPair (Contrib.BHYP.periodicLaw (Direction N) L)
        k (extendL2 B hgeometry σ f) (extendL2 B hgeometry σ g) z
          ∂((Contrib.BHYP.periodicLaw (Direction N) L).prod
            (Contrib.BHYP.periodicLaw (Direction N) L))) =
        ∫ z, Contrib.BHYP.kernelPair μ k' f g z ∂(μ.prod μ) := by
  dsimp only
  let μ := B.law.restrict (colorAllowed B σ)
  let ν := Contrib.BHYP.periodicLaw (Direction N) L
  let F := Contrib.BHYP.kernelPair ν k (extendL2 B hgeometry σ f) (extendL2 B hgeometry σ g)
  let e := (flattenMeasurable N L).prodCongr (flattenMeasurable N L)
  let : IsFiniteMeasure B.law := sector_law_finite B hgeometry
  let : IsFiniteMeasure ν := by
    change IsFiniteMeasure (Contrib.BHYP.periodicLaw (Direction N) L)
    rw [← (flatten_preserving B hgeometry).map_eq]
    infer_instance
  have hp := (flatten_restrict_preserving B hgeometry σ).prod
    (flatten_restrict_preserving B hgeometry σ)
  have hres : Integrable F ((ν.restrict (flatAllowed B σ)).prod
      (ν.restrict (flatAllowed B σ))) := by
    rw [Measure.prod_restrict]
    exact hi.restrict
  have heq : (fun z => F (e z)) =ᵐ[μ.prod μ]
      Contrib.BHYP.kernelPair μ (fun x y => k (flatten N L x) (flatten N L y)) f g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (extendL2_coe_flatten B hgeometry σ g),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (extendL2_coe_flatten B hgeometry σ f)]
      with z hg hf
    dsimp only [Function.comp_apply] at hg hf
    change star (extendL2 B hgeometry σ g (flatten N L z.1)) *
      k (flatten N L z.1) (flatten N L z.2) *
      extendL2 B hgeometry σ f (flatten N L z.2) = _
    rw [hg, hf]
    rfl
  have hcomp : Integrable (fun z => F (e z)) (μ.prod μ) :=
    hp.integrable_comp_of_integrable hres
  refine ⟨hcomp.congr heq, ?_⟩
  have hsupport : ∀ᵐ z ∂ν.prod ν, z ∉ flatAllowed B σ ×ˢ flatAllowed B σ → F z = 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (extendL2_supported B hgeometry σ g),
      Measure.quasiMeasurePreserving_snd.ae (extendL2_supported B hgeometry σ f)]
      with z hg hf hz
    change star (extendL2 B hgeometry σ g z.1) * k z.1 z.2 *
      extendL2 B hgeometry σ f z.2 = 0
    by_cases hx : z.1 ∈ flatAllowed B σ
    · have hy : z.2 ∉ flatAllowed B σ := fun hy => hz ⟨hx, hy⟩
      rw [hf hy, mul_zero]
    · rw [hg hx, star_zero, zero_mul, zero_mul]
  calc
    ∫ z, F z ∂ν.prod ν = ∫ z in flatAllowed B σ ×ˢ flatAllowed B σ, F z ∂ν.prod ν :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hsupport).symm
    _ = ∫ z, F z ∂(ν.restrict (flatAllowed B σ)).prod (ν.restrict (flatAllowed B σ)) := by
      rw [Measure.prod_restrict]
    _ = ∫ z, F (e z) ∂μ.prod μ := (hp.integral_comp e.measurableEmbedding F).symm
    _ = _ := integral_congr_ae heq

end SFLean.Full.W.WSFK01
