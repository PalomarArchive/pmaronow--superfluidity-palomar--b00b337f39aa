module

public import SFLean.W.CMM07.Core
public import SFLean.Full.Contrib.CMM07.SpectralGaps
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Topology ContDiff

namespace SFLean.Full.W.CMM07
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths

theorem submodule_eq_top_of_real_tests
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (S : Set E) (hS : IsOpen S) (hae : ∀ᵐ x ∂μ, x ∈ S)
    (Q : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace Q]
    (htest : ∀ (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
      tsupport φ ⊆ S → (AMM18.real_test_memLp μ φ hφ hc).toLp _ ∈ Q) :
    Q = ⊤ := by
  have hzero (f : Lp ℂ 2 μ) (ho : f ∈ Qᗮ) : f = 0 := by
    have hz := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn S)
      (fun φ hφ hc hsub => ?_)
    · apply Lp.ext
      filter_upwards [hz, hae, Lp.coeFn_zero ℂ 2 μ] with x hx hxS hx0
      exact (hx hxS).trans hx0.symm
    · exact (AMM18.real_test_inner μ φ (AMM18.real_test_memLp μ φ hφ hc) f).2.trans
        (ho _ (htest φ hφ hc hsub))
  apply top_unique
  intro f _
  obtain ⟨g, hg, h, hh, rfl⟩ := Q.exists_add_mem_mem_orthogonal f
  rw [hzero h hh, add_zero]
  exact hg

theorem container_real_test_mem_carrier (a : PathJob)
    (U : Set R3) (hgeo : a.q.geometry = .container U)
    (σ : Assignment a.q.N (a.nstar + 1))
    [IsLocallyFiniteMeasure (a.geometry.law.restrict (colorAllowed a.geometry σ))]
    (φ : Start a.q.N → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ colorAllowed a.geometry σ) :
    (AMM18.real_test_memLp (a.geometry.law.restrict (colorAllowed a.geometry σ))
      φ hφ hc).toLp _ ∈
      Operators.physicalSpace (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) := by
  let S := colorAllowed a.geometry σ
  let μ := a.geometry.law.restrict S
  have : IsAddHaarMeasure (configurationLebesgue a.q.N) := by
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  have hμ : μ = (configurationLebesgue a.q.N).restrict S := by
    change (Thermal.Slab.positionLaw a.q.geometry a.q.N).restrict S = _
    rw [hgeo]
    rfl
  have : IsLocallyFiniteMeasure μ := by rw [hμ]; infer_instance
  let f : Start a.q.N → ℂ := fun x => (φ x : ℂ)
  have hfs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hφ
  have hfc : HasCompactSupport f := hc.comp_left (show Complex.ofReal 0 = 0 from rfl)
  have hfsu : tsupport f ⊆ S :=
    (tsupport_comp_subset (g := Complex.ofReal) (by simp) φ).trans hsub
  have hf : MemLp f 2 μ := hfs.continuous.memLp_of_hasCompactSupport hfc
  have hg : ∀ p, MemLp (liftedDerivative (pathCharts a) f p) 2 μ := by
    intro p
    let v : Start a.q.N := Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2)
    have hcont : Continuous (fun x => fderiv ℝ f x v) :=
      (hfs.continuous_fderiv (by simp)).clm_apply continuous_const
    have hmem := hcont.memLp_of_hasCompactSupport (p := 2) (μ := μ)
      (hfc.fderiv_apply ℝ v)
    change MemLp (fun x => fderiv ℝ (fun y : Start a.q.N =>
      f (fun i => Thermal.Slab.canonical a.q.geometry (y i))) x v) 2 μ
    rw [hgeo]
    exact hmem
  let z : SectorJet (d := 3) a.geometry σ :=
    WithLp.toLp 2 (fun p => match p with
      | none => hf.toLp f
      | some j => (hg j).toLp (liftedDerivative (pathCharts a) f j))
  have hz : z ∈ sectorSmoothCore a.geometry (pathCharts a) σ := by
    refine ⟨f, ?_, hfc, hfsu, hf, hg, ?_⟩
    · simpa only [pathCharts, hgeo, Thermal.Slab.canonical, id_eq] using hfs
    · apply PiLp.ext
      intro p
      cases p <;> rfl
  exact (Submodule.span ℂ _).le_topologicalClosure
    (Submodule.subset_span ⟨z, subset_closure hz, rfl⟩)

theorem native_core_density_container (a : PathJob) (ha : a.Valid)
    (U : Set R3) (hgeo : a.q.geometry = .container U)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    Operators.physicalSpace (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) = ⊤ := by
  let S := colorAllowed a.geometry σ
  let μ := a.geometry.law.restrict S
  have hS : IsOpen S := AMM18.native_colorAllowed_open a ha σ
  have : IsAddHaarMeasure (configurationLebesgue a.q.N) := by
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  have hμ : μ = (configurationLebesgue a.q.N).restrict S := by
    change (Thermal.Slab.positionLaw a.q.geometry a.q.N).restrict S = _
    rw [hgeo]
    rfl
  have : IsLocallyFiniteMeasure μ := by rw [hμ]; infer_instance
  apply submodule_eq_top_of_real_tests μ S hS (ae_restrict_mem hS.measurableSet)
  intro φ hφ hc hsub
  exact container_real_test_mem_carrier a U hgeo σ φ hφ hc hsub

theorem NativeCoreDensityStatement_of_torus
    (h : SFLean.Full.Contrib.CMM07.TorusCoreDensityStatement) :
    SFLean.Full.Contrib.CMM07.NativeCoreDensityStatement := by
  intro a ha σ
  cases hgeo : a.q.geometry with
  | torus L => exact h a ha L hgeo σ
  | container U => exact native_core_density_container a ha U hgeo σ

end SFLean.Full.W.CMM07
