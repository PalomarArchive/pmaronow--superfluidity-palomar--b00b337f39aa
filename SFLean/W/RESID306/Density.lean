module

public import SFLean.W.RESID306.PeriodicTests
public import SFLean.W.CMM07.Density

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Topology ContDiff

namespace SFLean.Full.W.RESID306
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths

theorem torus_real_test_mem_carrier (a : PathJob)
    (L : Length) (hgeo : a.q.geometry = .torus L)
    (σ : Assignment a.q.N (a.nstar + 1))
    [IsLocallyFiniteMeasure (a.geometry.law.restrict (colorAllowed a.geometry σ))]
    (φ : Start a.q.N → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ colorAllowed a.geometry σ ∩ AMM18.openCube a.q.N L) :
    (AMM18.real_test_memLp (a.geometry.law.restrict (colorAllowed a.geometry σ))
      φ hφ hc).toLp _ ∈
      Operators.physicalSpace (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) := by
  let S := colorAllowed a.geometry σ
  let μ := a.geometry.law.restrict S
  let f : Start a.q.N → ℂ := fun x => (φ x : ℂ)
  have hfs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hφ
  have hfc : HasCompactSupport f := hc.comp_left (show Complex.ofReal 0 = 0 from rfl)
  have hsu : tsupport f ⊆ S ∩ AMM18.openCube a.q.N L :=
    (tsupport_comp_subset (g := Complex.ofReal) (by simp) φ).trans hsub
  have hf : MemLp f 2 μ := hfs.continuous.memLp_of_hasCompactSupport hfc
  have hlift : ContDiff ℝ ∞
      (fun y : Start a.q.N => f (fun i => (pathCharts a).project (y i))) := by
    change ContDiff ℝ ∞ (fun y : Start a.q.N =>
      f (fun i => Thermal.Slab.canonical a.q.geometry (y i)))
    rw [hgeo]
    exact periodic_test_smooth a.q.N L hfs hfc (fun _ hx => (hsu hx).2)
  have hae : ∀ᵐ x ∂μ, x ∈ AMM18.openCube a.q.N L := by
    apply ae_restrict_of_ae
    change ∀ᵐ x ∂Thermal.Slab.positionLaw a.q.geometry a.q.N, _
    rw [hgeo]
    exact AMM18.openCube_ae _ _
  have hg : ∀ p, MemLp (liftedDerivative (pathCharts a) f p) 2 μ := by
    intro p
    let v : Start a.q.N := Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2)
    have hcont : Continuous (fun x => fderiv ℝ f x v) :=
      (hfs.continuous_fderiv (by simp)).clm_apply continuous_const
    have hmem := hcont.memLp_of_hasCompactSupport (p := 2) (μ := μ)
      (hfc.fderiv_apply ℝ v)
    apply MemLp.ae_eq ?_ hmem
    filter_upwards [hae] with x hx
    change fderiv ℝ f x v = fderiv ℝ (fun y : Start a.q.N =>
      f (fun i => Thermal.Slab.canonical a.q.geometry (y i))) x v
    rw [hgeo]
    exact congrArg (fun D => D v)
      (periodic_test_derivative a.q.N L f hx (hfs.differentiable (by simp) x)).symm
  let z : SectorJet (d := 3) a.geometry σ :=
    WithLp.toLp 2 (fun p => match p with
      | none => hf.toLp f
      | some j => (hg j).toLp (liftedDerivative (pathCharts a) f j))
  have hz : z ∈ sectorSmoothCore a.geometry (pathCharts a) σ := by
    refine ⟨f, hlift, hfc, fun _ hx => (hsu hx).1, hf, hg, ?_⟩
    apply PiLp.ext
    intro p
    cases p <;> rfl
  exact (Submodule.span ℂ _).le_topologicalClosure
    (Submodule.subset_span ⟨z, subset_closure hz, rfl⟩)

theorem native_core_density_torus (a : PathJob) (ha : a.Valid)
    (L : Length) (hgeo : a.q.geometry = .torus L)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    Operators.physicalSpace (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) = ⊤ := by
  let S := colorAllowed a.geometry σ
  let U := S ∩ AMM18.openCube a.q.N L
  let μ := a.geometry.law.restrict S
  have hS : IsOpen S := AMM18.native_colorAllowed_open a ha σ
  have hU : IsOpen U := hS.inter (AMM18.openCube_open _ _)
  have : IsAddHaarMeasure (configurationLebesgue a.q.N) := by
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  have hμ : μ = (configurationLebesgue a.q.N).restrict
      (S ∩ fundamentalCube a.q.N L) := by
    change (Thermal.Slab.positionLaw a.q.geometry a.q.N).restrict S = _
    rw [hgeo]
    exact Measure.restrict_restrict hS.measurableSet
  have : IsLocallyFiniteMeasure μ := by rw [hμ]; infer_instance
  have hae : ∀ᵐ x ∂μ, x ∈ U := by
    have hcell : ∀ᵐ x ∂a.geometry.law, x ∈ AMM18.openCube a.q.N L := by
      change ∀ᵐ x ∂Thermal.Slab.positionLaw a.q.geometry a.q.N, _
      rw [hgeo]
      exact AMM18.openCube_ae _ _
    filter_upwards [ae_restrict_mem hS.measurableSet, ae_restrict_of_ae hcell] with x hx hc
    exact ⟨hx, hc⟩
  apply CMM07.submodule_eq_top_of_real_tests μ U hU hae
  intro φ hφ hc hsub
  exact torus_real_test_mem_carrier a L hgeo σ φ hφ hc hsub

theorem TorusCoreDensityStatement_holds :
    SFLean.Full.Contrib.CMM07.TorusCoreDensityStatement := by
  intro a ha L hgeo σ
  exact native_core_density_torus a ha L hgeo σ

theorem NativeCoreDensityStatement_holds :
    SFLean.Full.Contrib.CMM07.NativeCoreDensityStatement :=
  CMM07.NativeCoreDensityStatement_of_torus TorusCoreDensityStatement_holds

end SFLean.Full.W.RESID306
