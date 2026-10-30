module

public import SFLean.W.RESID404.Representative
public import SFLean.Full.Contrib.RESID404.Chart
public import SFLean.Full.Contrib.RESID4.Native

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.W.RESID404
open SFLean.Full.Defs.Paths
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID311

variable (a : Contrib.CMM.Application) (ha : a.Valid) (L : Length)
  (hgeo : a.q.geometry = .torus L) (σ : Assignment a.q.N (a.nstar + 1))

theorem image_of_descent (h : Contrib.RESID404.DescentStatement)
    (z : SectorJet (d := 3) a.geometry σ)
    (hz : z ∈ sectorSmoothCore a.geometry (pathCharts a) σ) :
    Fix2.MAG.mapJet (RESID311.extendL2 a ha L hgeo σ) z ∈
      Contrib.BHYP.periodicSmoothJets (Direction a.q.N) L (allowed a L σ) := by
  obtain ⟨f, hfs, hfc, hs, hf, hg, rfl⟩ := hz
  obtain ⟨g, hgs, hgc, hsup, heq, hder, hd0⟩ := h a ha L hgeo σ f hfs hfc hs
  have hG := (RESID311.allowed_open a ha L hgeo σ).measurableSet
  have hg0 : ∀ x ∉ allowed a L σ, g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hsup h))
  have hgm : MemLp g 2 (Contrib.BHYP.periodicLaw (Direction a.q.N) L) := by
    apply WSFK01.memLp_of_restrict_zero _ _ hG
    · have ht := hf.comp_measurePreserving (RESID311.representative_restrict_preserving a ha L hgeo σ)
      exact (memLp_congr_ae (Eventually.of_forall heq)).mpr ht
    · exact hg0
  have hgrad (p : Direction a.q.N) :
      MemLp (Contrib.BHYP.periodicDerivative (Direction a.q.N) L g p) 2
        (Contrib.BHYP.periodicLaw (Direction a.q.N) L) := by
    apply WSFK01.memLp_of_restrict_zero _ _ hG
    · have ht := (hg p).comp_measurePreserving (RESID311.representative_restrict_preserving a ha L hgeo σ)
      exact (memLp_congr_ae (Eventually.of_forall (hder p))).mpr ht
    · exact hd0 p
  refine ⟨g, hgs, hgc, hsup, hgm, hgrad, ?_⟩
  apply PiLp.ext
  intro p
  cases p with
  | none => exact extend_toLp a ha L hgeo σ f g hf hgm hg0 (fun x _ => heq x)
  | some p =>
    exact extend_toLp a ha L hgeo σ _ _ (hg p) (hgrad p)
      (hd0 p) (fun x _ => hder p x)

theorem preimage_of_representative (h : Contrib.RESID404.RepresentativeStatement)
    (u : Operators.FormJet (Contrib.BHYP.PeriodicL2 (Direction a.q.N) L) (Direction a.q.N))
    (hu : u ∈ Contrib.BHYP.periodicSmoothJets (Direction a.q.N) L (allowed a L σ)) :
    ∃ z ∈ sectorSmoothCore a.geometry (pathCharts a) σ,
      Fix2.MAG.mapJet (RESID311.extendL2 a ha L hgeo σ) z = u := by
  obtain ⟨g, hgs, hgc, hsup, hg, hd, rfl⟩ := hu
  obtain ⟨f, hfs, hfc, hs, heq, hder⟩ := h a ha L hgeo σ g hgs hgc hsup
  have hrep : ∀ᵐ x ∂Contrib.CMM08.sectorLaw a σ,
      Contrib.RESID311.representative a.q.N L (project a.q.N L x) = x := by
    change ∀ᵐ x ∂(Thermal.Slab.positionLaw a.q.geometry a.q.N).restrict _, _
    rw [hgeo]
    exact ae_restrict_of_ae (RESID311.representative_project a.q.N L)
  have hp := project_restrict_preserving a ha L hgeo σ
  have hf : MemLp f 2 (Contrib.CMM08.sectorLaw a σ) := by
    have ht := (hg.restrict (allowed a L σ)).comp_measurePreserving hp
    apply (memLp_congr_ae ?_).mp ht
    filter_upwards [hrep] with x hx
    change g (project a.q.N L x) = f x
    simpa only [id_eq, hx] using (heq (project a.q.N L x)).symm
  have hgrad (p : Direction a.q.N) :
      MemLp (liftedDerivative (pathCharts a) f p) 2 (Contrib.CMM08.sectorLaw a σ) := by
    have ht := ((hd p).restrict (allowed a L σ)).comp_measurePreserving hp
    apply (memLp_congr_ae ?_).mp ht
    filter_upwards [hrep] with x hx
    change Contrib.BHYP.periodicDerivative (Direction a.q.N) L g p (project a.q.N L x) = _
    simpa only [id_eq, hx] using (hder p (project a.q.N L x)).symm
  refine ⟨Operators.makeJet (hf.toLp f)
    (fun p => (hgrad p).toLp (liftedDerivative (pathCharts a) f p)), ?_, ?_⟩
  · refine ⟨f, hfs, hfc, hs, hf, hgrad, ?_⟩
    apply PiLp.ext
    intro p
    cases p <;> rfl
  · have hg0 : ∀ x ∉ allowed a L σ, g x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (hsup h))
    have hd0 (p : Direction a.q.N) : ∀ x ∉ allowed a L σ,
        Contrib.BHYP.periodicDerivative (Direction a.q.N) L g p x = 0 := by
      intro x hx
      exact periodic_derivative_zero L g p x (fun ht => hx (hsup ht))
    apply PiLp.ext
    intro p
    cases p with
    | none => exact extend_toLp a ha L hgeo σ f g hf hg hg0 (fun x _ => (heq x).symm)
    | some p =>
      exact extend_toLp a ha L hgeo σ _ _ (hgrad p) (hd p)
        (hd0 p) (fun x _ => (hder p x).symm)

theorem PeriodicCoreChartStatement_of_residuals
    (hd : Contrib.RESID404.DescentStatement)
    (hr : Contrib.RESID404.RepresentativeStatement) :
    Contrib.RESID4.PeriodicCoreChartStatement := by
  intro a ha L hgeo σ
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact image_of_descent a ha L hgeo σ hd z hz
  · exact fun u hu => preimage_of_representative a ha L hgeo σ hr u hu

theorem PeriodicCoreChartStatement_holds :
    Contrib.RESID4.PeriodicCoreChartStatement :=
  PeriodicCoreChartStatement_of_residuals DescentStatement_holds RepresentativeStatement_holds

end SFLean.Full.W.RESID404
