module

public import SFLean.W.RESID311.Coordinates
public import SFLean.W.CMM08.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.RESID311
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID311

variable (a : Contrib.CMM.Application) (ha : a.Valid) (L : Length)
  (hgeo : a.q.geometry = .torus L) (σ : Assignment a.q.N (a.nstar + 1))

 theorem kernelPair_transport
    (k : Flat a.q.N L → Flat a.q.N L → ℂ)
    (k' : Start a.q.N → Start a.q.N → ℂ)
    (hk' : Measurable (fun z : Start a.q.N × Start a.q.N => k' z.1 z.2))
    (hk : ∀ᵐ xy ∂(Contrib.CMM08.sectorLaw a σ).prod (Contrib.CMM08.sectorLaw a σ),
      k (Contrib.RESID311.project a.q.N L xy.1) (Contrib.RESID311.project a.q.N L xy.2) =
        k' xy.1 xy.2)
    (f g : SectorSpace a.geometry σ)
    (hi : Integrable (Contrib.BHYP.kernelPair
      (Contrib.BHYP.periodicLaw (Direction a.q.N) L) k
        (extendL2 a ha L hgeo σ f) (extendL2 a ha L hgeo σ g))
      ((Contrib.BHYP.periodicLaw (Direction a.q.N) L).prod
        (Contrib.BHYP.periodicLaw (Direction a.q.N) L))) :
    Integrable (Contrib.BHYP.kernelPair (Contrib.CMM08.sectorLaw a σ) k' f g)
      ((Contrib.CMM08.sectorLaw a σ).prod (Contrib.CMM08.sectorLaw a σ)) ∧
    (∫ z, Contrib.BHYP.kernelPair (Contrib.BHYP.periodicLaw (Direction a.q.N) L)
      k (extendL2 a ha L hgeo σ f) (extendL2 a ha L hgeo σ g) z
        ∂(Contrib.BHYP.periodicLaw (Direction a.q.N) L).prod
          (Contrib.BHYP.periodicLaw (Direction a.q.N) L)) =
      ∫ z, Contrib.BHYP.kernelPair (Contrib.CMM08.sectorLaw a σ) k' f g z
        ∂(Contrib.CMM08.sectorLaw a σ).prod (Contrib.CMM08.sectorLaw a σ) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let μ := Contrib.CMM08.sectorLaw a σ
  let ν := Contrib.BHYP.periodicLaw (Direction a.q.N) L
  let G := allowed a L σ
  let r := Contrib.RESID311.representative a.q.N L
  let R := Prod.map r r
  let F := Contrib.BHYP.kernelPair μ k' f g
  let Q := Contrib.BHYP.kernelPair ν k
    (extendL2 a ha L hgeo σ f) (extendL2 a ha L hgeo σ g)
  let : IsFiniteMeasure ν := by
    let : Fact (0 < L.val) := ⟨L.property⟩
    unfold ν Contrib.BHYP.periodicLaw
    let : IsFiniteMeasure (Operators.circleLaw L) := by rw [OPW001.circleLaw_eq]; infer_instance
    infer_instance
  let : IsFiniteMeasure μ := CMM08.sector_law_finite a ha σ
  have hp : MeasurePreserving R ((ν.restrict G).prod (ν.restrict G)) (μ.prod μ) :=
    (representative_restrict_preserving a ha L hgeo σ).prod
      (representative_restrict_preserving a ha L hgeo σ)
  have hF : Measurable F :=
        (continuous_star.measurable.comp ((Lp.stronglyMeasurable g).measurable.comp measurable_fst) |>.mul hk').mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  have heq : Q =ᵐ[(ν.restrict G).prod (ν.restrict G)] F ∘ R := by
    have hf : extendL2 a ha L hgeo σ f =ᵐ[ν.restrict G]
        G.indicator (fun x => f (r x)) :=
      ae_restrict_of_ae (extendL2_coe a ha L hgeo σ f)
    have hg : extendL2 a ha L hgeo σ g =ᵐ[ν.restrict G]
        G.indicator (fun x => g (r x)) :=
      ae_restrict_of_ae (extendL2_coe a ha L hgeo σ g)
    filter_upwards [hp.quasiMeasurePreserving.ae hk,
      Measure.quasiMeasurePreserving_fst.ae_eq_comp hg,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hf,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (allowed_measurable a ha L hgeo σ)),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (allowed_measurable a ha L hgeo σ))]
      with z hk hg hf hx hy
    dsimp only [Function.comp_apply] at hg hf
    change star (extendL2 a ha L hgeo σ g z.1) * k z.1 z.2 *
      extendL2 a ha L hgeo σ f z.2 = star (g (r z.1)) * k' (r z.1) (r z.2) * f (r z.2)
    rw [hg, hf, indicator_of_mem hx, indicator_of_mem hy]
    have hkk : k z.1 z.2 = k' (r z.1) (r z.2) := by
      change k (Contrib.RESID311.project a.q.N L (r z.1))
        (Contrib.RESID311.project a.q.N L (r z.2)) = k' (r z.1) (r z.2) at hk
      simpa only [r, project_representative] using hk
    rw [hkk]
  have hres : Integrable Q ((ν.restrict G).prod (ν.restrict G)) := by
    rw [Measure.prod_restrict]
    exact hi.restrict
  refine ⟨(hp.integrable_comp hF.aestronglyMeasurable).mp (hres.congr heq), ?_⟩
  have hs : ∀ᵐ z ∂ν.prod ν, z ∉ G ×ˢ G → Q z = 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (extendL2_supported a ha L hgeo σ g),
      Measure.quasiMeasurePreserving_snd.ae (extendL2_supported a ha L hgeo σ f)]
      with z hg hf hz
    change star (extendL2 a ha L hgeo σ g z.1) * k z.1 z.2 *
      extendL2 a ha L hgeo σ f z.2 = 0
    by_cases hx : z.1 ∈ G
    · rw [hf (fun hy => hz ⟨hx, hy⟩), mul_zero]
    · rw [hg hx, star_zero, zero_mul, zero_mul]
  calc
    ∫ z, Q z ∂ν.prod ν = ∫ z in G ×ˢ G, Q z ∂ν.prod ν :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hs).symm
    _ = ∫ z, Q z ∂(ν.restrict G).prod (ν.restrict G) := by rw [Measure.prod_restrict]
    _ = ∫ z, F (R z) ∂(ν.restrict G).prod (ν.restrict G) := integral_congr_ae heq
    _ = ∫ z, F z ∂μ.prod μ := by
      have he := integral_map hp.measurable.aemeasurable
        (show AEStronglyMeasurable F (((ν.restrict G).prod (ν.restrict G)).map R) by
          rw [hp.map_eq]
          exact hF.aestronglyMeasurable)
      rw [hp.map_eq] at he
      exact he.symm

end SFLean.Full.W.RESID311
