module

public import SFLean.W.RESID310.L2

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID310
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.CMM08

variable (a : Contrib.CMM.Application) (ha : a.Valid)
  (U : Set R3) (hgeo : a.q.geometry = .container U)
  (σ : Assignment a.q.N (a.nstar + 1))

theorem kernelPair_transport
    (k : Contrib.BHYP.Euclidean (Direction a.q.N) →
      Contrib.BHYP.Euclidean (Direction a.q.N) → ℂ) (f g : SectorSpace a.geometry σ)
    (hi : Integrable (Contrib.BHYP.kernelPair (Contrib.BHYP.euclideanLaw (Direction a.q.N))
      k (extendL2 a ha U hgeo σ f) (extendL2 a ha U hgeo σ g))
      ((Contrib.BHYP.euclideanLaw (Direction a.q.N)).prod
        (Contrib.BHYP.euclideanLaw (Direction a.q.N)))) :
    Integrable (Contrib.BHYP.kernelPair (sectorLaw a σ)
      (fun x y => k (flatten a.q.N x) (flatten a.q.N y)) f g)
        ((sectorLaw a σ).prod (sectorLaw a σ)) ∧
    (∫ z, Contrib.BHYP.kernelPair (Contrib.BHYP.euclideanLaw (Direction a.q.N))
      k (extendL2 a ha U hgeo σ f) (extendL2 a ha U hgeo σ g) z
        ∂((Contrib.BHYP.euclideanLaw (Direction a.q.N)).prod
          (Contrib.BHYP.euclideanLaw (Direction a.q.N)))) =
    ∫ z, Contrib.BHYP.kernelPair (sectorLaw a σ)
      (fun x y => k (flatten a.q.N x) (flatten a.q.N y)) f g z
        ∂((sectorLaw a σ).prod (sectorLaw a σ)) := by
  let μ := sectorLaw a σ
  let ν := Contrib.BHYP.euclideanLaw (Direction a.q.N)
  let F := Contrib.BHYP.kernelPair ν k
    (extendL2 a ha U hgeo σ f) (extendL2 a ha U hgeo σ g)
  let e := (flattenMeasurable a.q.N).prodCongr (flattenMeasurable a.q.N)
  let : SigmaFinite a.geometry.law := by
    rw [native_law a U hgeo]
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  let : SigmaFinite ν := by dsimp [ν, Contrib.BHYP.euclideanLaw]; infer_instance
  have hp := (flatten_restrict_preserving a ha U hgeo σ).prod
    (flatten_restrict_preserving a ha U hgeo σ)
  have hres : Integrable F ((ν.restrict (flatAllowed a σ)).prod
      (ν.restrict (flatAllowed a σ))) := by
    rw [Measure.prod_restrict]
    exact hi.restrict
  have heq : (fun z => F (e z)) =ᵐ[μ.prod μ]
      Contrib.BHYP.kernelPair μ (fun x y => k (flatten a.q.N x) (flatten a.q.N y)) f g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (extendL2_coe_flatten a ha U hgeo σ g),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (extendL2_coe_flatten a ha U hgeo σ f)]
      with z hg hf
    dsimp only [Function.comp_apply] at hg hf
    change star (extendL2 a ha U hgeo σ g (flatten a.q.N z.1)) *
      k (flatten a.q.N z.1) (flatten a.q.N z.2) *
      extendL2 a ha U hgeo σ f (flatten a.q.N z.2) = _
    rw [hg, hf]
    rfl
  have hcomp : Integrable (fun z => F (e z)) (μ.prod μ) :=
    hp.integrable_comp_of_integrable hres
  refine ⟨hcomp.congr heq, ?_⟩
  have hsupport : ∀ᵐ z ∂ν.prod ν, z ∉ flatAllowed a σ ×ˢ flatAllowed a σ → F z = 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (extendL2_supported a ha U hgeo σ g),
      Measure.quasiMeasurePreserving_snd.ae (extendL2_supported a ha U hgeo σ f)]
      with z hg hf hz
    change star (extendL2 a ha U hgeo σ g z.1) * k z.1 z.2 *
      extendL2 a ha U hgeo σ f z.2 = 0
    by_cases hx : z.1 ∈ flatAllowed a σ
    · have hy : z.2 ∉ flatAllowed a σ := fun hy => hz ⟨hx, hy⟩
      rw [hf hy, mul_zero]
    · rw [hg hx, star_zero, zero_mul, zero_mul]
  calc
    ∫ z, F z ∂ν.prod ν = ∫ z in flatAllowed a σ ×ˢ flatAllowed a σ, F z ∂ν.prod ν :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hsupport).symm
    _ = ∫ z, F z ∂(ν.restrict (flatAllowed a σ)).prod (ν.restrict (flatAllowed a σ)) := by
      rw [Measure.prod_restrict]
    _ = ∫ z, F (e z) ∂μ.prod μ := (hp.integral_comp e.measurableEmbedding F).symm
    _ = _ := integral_congr_ae heq

end SFLean.Full.W.RESID310
