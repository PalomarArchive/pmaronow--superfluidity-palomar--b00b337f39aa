module

public import SFLean.W.RESID414S.Weights
public import SFLean.W.RESID414.Pairing
public import SFLean.W.RESID319.Pairing

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID414S
open SFLean.Full.Contrib
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich

theorem kernelPair_transport (a : AMM.Application) (ha : a.Valid)
    (W : R3 → ℝ) (hW : Thermal.Slab.boundedField (SUPT.native a.q).geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration)
    (f g : SectorSpace a.pathJob.geometry σ) :
    (∫ z : Start a.q.N × Start a.q.N,
      star (g z.1) * ((AMM.mixedFieldKernel a W t.val σ z.1 z.2).toReal : ℂ) * f z.2
      ∂(AMM24.sectorLaw a σ).prod (AMM24.sectorLaw a σ)) =
    ∫ z : Configuration a.q.N (SUPT.length a.q) × Configuration a.q.N (SUPT.length a.q),
      star (sectorEquiv a ha σ g z.1) *
        ((SUPT.colorPathKernel (SUPT.length a.q) (quotientGeometry a) σ
          (quotientPotential a W) t z.1 z.2).toReal : ℂ) * sectorEquiv a ha σ f z.2
      ∂((quotientGeometry a).law.restrict (colorAllowed (quotientGeometry a) σ)).prod
        ((quotientGeometry a).law.restrict (colorAllowed (quotientGeometry a) σ)) := by
  let μ := AMM24.sectorLaw a σ
  let ν := (quotientGeometry a).law.restrict (colorAllowed (quotientGeometry a) σ)
  let r := representative a.q.N (SUPT.length a.q)
  let : IsFiniteMeasure μ := RESID21.sectorLaw_finite a σ
  let : IsFiniteMeasure (quotientGeometry a).law :=
    WSFK.sector_law_finite (quotientGeometry a) (quotient_geometric a)
  let : IsFiniteMeasure ν := inferInstance
  have hr := representative_sector_preserving a ha σ
  let F : Start a.q.N × Start a.q.N → ℂ := fun z =>
    star (g z.1) * ((AMM.mixedFieldKernel a W t.val σ z.1 z.2).toReal : ℂ) * f z.2
  have hF : Measurable F :=
    ((continuous_star.measurable.comp ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul
      (Complex.measurable_ofReal.comp
        (AMM29.measurable_mixedFieldKernel a ha W hW t.val σ).ennreal_toReal)).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  have hp := hr.prod hr
  have htransport : (∫ z, F z ∂μ.prod μ) = ∫ z, F (Prod.map r r z) ∂ν.prod ν := by
    have he := integral_map hp.measurable.aemeasurable
      (show AEStronglyMeasurable F ((ν.prod ν).map (Prod.map r r)) by
        rw [hp.map_eq]
        exact hF.aestronglyMeasurable)
    rw [hp.map_eq] at he
    exact he
  change (∫ z, F z ∂μ.prod μ) = _
  rw [htransport]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (sectorEquiv_coe a ha σ g),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (sectorEquiv_coe a ha σ f)] with z hg hf
  simp only [Function.comp_apply] at hg hf
  change star (g (r z.1)) *
      ((AMM.mixedFieldKernel a W t.val σ (r z.1) (r z.2)).toReal : ℂ) * f (r z.2) = _
  rw [hg, hf, colorPathKernel_eq_native a ha W hW σ t]

theorem SectorPairingStatement_holds : RESID414.SectorPairingStatement := by
  intro hfk a ha W hW D hD σ H hH hdom hform u hu f g
  obtain ⟨grad, hID⟩ := hD.2
  let U := sectorEquiv a ha σ
  let Q := quotientData a ha D grad
  have hQ := quotientData_linked a ha D grad hD.1 hID
  have hfield := quotient_fieldLinked a ha D W hW grad σ H hdom hform
  have hrep := (hfk a.q.N (a.nstar + 1) (SUPT.length a.q) (quotientGeometry a) Q
    (quotient_geometric a) (quotient_bounds a ha) hQ σ
    (quotientPotential a W) (quotientPotential_measurable a W hW.1)
    ⟨a.q.N, quotientPotential_bound a W hW⟩ (mapHamiltonian U H) hH hfield ⟨u, hu⟩).2
  let : IsFiniteMeasure (quotientGeometry a).law :=
    WSFK.sector_law_finite (quotientGeometry a) (quotient_geometric a)
  calc
    inner ℂ g (heat H u f) = inner ℂ (U g) (heat (mapHamiltonian U H) u (U f)) := by
      rw [← mapHamiltonian_heat U H hH u hu f, U.inner_map_map]
    _ = _ := (RESID319.represented_pairing _ _ _ hrep (U f) (U g)).symm
    _ = _ := (kernelPair_transport a ha W hW σ ⟨u, hu⟩ f g).symm

theorem TorusSectorFieldStatement_holds : RESID4.TorusSectorFieldStatement :=
  RESID414.TorusSectorFieldStatement_of_pairing SectorPairingStatement_holds

end SFLean.Full.W.RESID414S
