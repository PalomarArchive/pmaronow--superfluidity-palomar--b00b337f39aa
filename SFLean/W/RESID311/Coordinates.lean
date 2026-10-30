module

public import SFLean.Full.Contrib.RESID311.Model
public import SFLean.W.WSFK01.Derivatives
public import SFLean.W.DEDUP202.Transport
public import SFLean.W.AMM18.NativeInjective
public import SFLean.W.MGX078.Transport
public import SFLean.W.OPW030.Gibbs

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.RESID311
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID311

 theorem flatten_preserving (N : ℕ) (L : Length) :
    MeasurePreserving (WSFK.flatten N L) (Operators.torusLaw N L)
      (Contrib.BHYP.periodicLaw (Direction N) L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let : IsFiniteMeasure (Operators.circleLaw L) := by
    rw [OPW001.circleLaw_eq]
    infer_instance
  refine ⟨WSFK.measurable_flatten N L, ?_⟩
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (WSFK.measurable_flatten N L) (MeasurableSet.univ_pi hs)]
  have he : (WSFK.flatten N L) ⁻¹' (univ.pi s) =
      univ.pi (fun i : Fin N => univ.pi (fun c : Fin 3 => s (i,c))) := by
    ext x
    simp only [mem_preimage, mem_univ_pi]
    exact Prod.forall
  rw [he, Operators.torusLaw, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : Direction N => Operators.circleLaw L (s p))).symm

 theorem representative_preserving (N : ℕ) (L : Length) :
    MeasurePreserving (Contrib.RESID311.representative N L) (Contrib.BHYP.periodicLaw (Direction N) L)
      (startLaw N L) := by
  have hu := MeasurePreserving.symm (WSFK01.flattenMeasurable N L)
    (flatten_preserving N L)
  exact (DEDUP202.representative_preserving N L).comp hu

 theorem representative_project (N : ℕ) (L : Length) :
    (fun X => Contrib.RESID311.representative N L (Contrib.RESID311.project N L X)) =ᵐ[startLaw N L] id :=
  DEDUP202.representative_project_ae N L

 theorem project_representative (N : ℕ) (L : Length) (x : Flat N L) :
    Contrib.RESID311.project N L (Contrib.RESID311.representative N L x) = x := by
  change WSFK.flatten N L (projectConfiguration N L
    (Defs.Paths.representative N L ((WSFK.flatten N L).symm x))) = x
  rw [PATH024.project_representative, Homeomorph.apply_symm_apply]

variable (a : Contrib.CMM.Application) (ha : a.Valid) (L : Length)
  (hgeo : a.q.geometry = .torus L) (σ : Assignment a.q.N (a.nstar + 1))

include ha hgeo

 theorem allowed_measurable : MeasurableSet (allowed a L σ) :=
  (AMM18.native_colorAllowed_open a ha σ).measurableSet.preimage
    (representative_preserving a.q.N L).measurable

 theorem allowed_open : IsOpen (allowed a L σ) := by
  have hq : IsQuotientMap (Contrib.BHYP.periodicProject (Direction a.q.N) L) :=
    (IsOpenQuotientMap.piMap (fun _ : Direction a.q.N =>
      (QuotientAddGroup.isOpenQuotientMap_mk :
        IsOpenQuotientMap (fun x : ℝ => (x : AddCircle L.val))))).isQuotientMap
  have hpre : Contrib.BHYP.periodicProject (Direction a.q.N) L ⁻¹' allowed a L σ =
      WSFK01.regroup a.q.N ⁻¹' colorAllowed a.geometry σ := by
    ext x
    change (fun i => Thermal.Slab.canonical (.torus L) (WSFK01.regroup a.q.N x i)) ∈
      colorAllowed a.geometry σ ↔ WSFK01.regroup a.q.N x ∈ colorAllowed a.geometry σ
    rw [← hgeo]
    exact F2SAN005.colorAllowed_canonical a σ _
  apply hq.isOpen_preimage.mp
  rw [hpre]
  exact (AMM18.native_colorAllowed_open a ha σ).preimage (WSFK01.regroup a.q.N).continuous

 theorem representative_restrict_preserving :
    MeasurePreserving (Contrib.RESID311.representative a.q.N L)
      ((Contrib.BHYP.periodicLaw (Direction a.q.N) L).restrict (allowed a L σ))
      (Contrib.CMM08.sectorLaw a σ) := by
  have h := (representative_preserving a.q.N L).restrict_preimage
    (AMM18.native_colorAllowed_open a ha σ).measurableSet
  have hm : Contrib.CMM08.sectorLaw a σ =
      (startLaw a.q.N L).restrict (colorAllowed a.geometry σ) := by
    change (Thermal.Slab.positionLaw a.q.geometry a.q.N).restrict _ = _
    rw [hgeo]
    rfl
  rw [hm]
  exact h

 def extendL2 : SectorSpace a.geometry σ →L[ℂ]
    Contrib.BHYP.PeriodicL2 (Direction a.q.N) L :=
  MGX078.maskedPullback (S := univ) (T := allowed a L σ)
    (a := representative a.q.N L) (allowed_measurable a ha L hgeo σ)
    (by simpa only [Measure.restrict_univ] using
      representative_restrict_preserving a ha L hgeo σ)

 theorem extendL2_coe (f : SectorSpace a.geometry σ) :
    extendL2 a ha L hgeo σ f =ᵐ[Contrib.BHYP.periodicLaw (Direction a.q.N) L]
      (allowed a L σ).indicator (fun x => f (Contrib.RESID311.representative a.q.N L x)) :=
  MGX078.maskedPullback_coe _ _ f

 theorem extendL2_norm (f : SectorSpace a.geometry σ) :
    ‖extendL2 a ha L hgeo σ f‖ = ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (extendL2_coe a ha L hgeo σ f),
    eLpNorm_indicator_eq_eLpNorm_restrict (allowed_measurable a ha L hgeo σ)]
  exact (congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
    (Lp.memLp f).aestronglyMeasurable
    (representative_restrict_preserving a ha L hgeo σ))).trans (Lp.norm_def f).symm

 def extendIsometry : SectorSpace a.geometry σ →ₗᵢ[ℂ]
    Contrib.BHYP.PeriodicL2 (Direction a.q.N) L where
  toLinearMap := (extendL2 a ha L hgeo σ).toLinearMap
  norm_map' := extendL2_norm a ha L hgeo σ

 theorem extendL2_supported (f : SectorSpace a.geometry σ) :
    ∀ᵐ x ∂Contrib.BHYP.periodicLaw (Direction a.q.N) L,
      x ∉ allowed a L σ → extendL2 a ha L hgeo σ f x = 0 := by
  filter_upwards [extendL2_coe a ha L hgeo σ f] with x hx hnot
  rw [hx, indicator_of_notMem hnot]

 theorem form_transport (u : SectorJet (d := 3) a.geometry σ) :
    form a L σ (Fix2.MAG.mapJet (extendL2 a ha L hgeo σ) u) =
      Contrib.CMM08.sectorForm a σ u := by
  unfold form Contrib.BHYP.scalarForm Contrib.CMM08.sectorForm rates
  simp only [Fix2.MAG.mapJet, Operators.makeJet, Operators.scalar, Operators.gradient,
    PiLp.toLp_apply, Option.elim_none, Option.elim_some, extendL2_norm]
  rw [integral_const_mul, OPW030.integral_norm_sq, extendL2_norm,
    Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

end SFLean.Full.W.RESID311
