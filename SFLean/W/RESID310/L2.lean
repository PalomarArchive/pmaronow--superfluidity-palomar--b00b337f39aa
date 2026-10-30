module

public import SFLean.W.RESID310.Coordinates
public import SFLean.W.MGX078.Transport
public import SFLean.Full.Fix2.MAG.Closure

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID310
open SFLean.Full.Defs.Paths
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.CMM08

variable (a : Contrib.CMM.Application) (ha : a.Valid)
  (U : Set R3) (hgeo : a.q.geometry = .container U)
  (σ : Assignment a.q.N (a.nstar + 1))

def extendL2 : SectorSpace a.geometry σ →L[ℂ] Contrib.BHYP.EuclideanL2 (Direction a.q.N) :=
  MGX078.maskedPullback (S := univ) (T := flatAllowed a σ) (a := unflatten a.q.N)
    (flatAllowed_open a ha σ).measurableSet
    (by simpa only [Measure.restrict_univ] using unflatten_restrict_preserving a ha U hgeo σ)

def restrictL2 : Contrib.BHYP.EuclideanL2 (Direction a.q.N) →L[ℂ] SectorSpace a.geometry σ :=
  MGX078.maskedPullback (S := flatAllowed a σ) (a := flatten a.q.N) MeasurableSet.univ
    (by simpa only [Measure.restrict_univ] using flatten_restrict_preserving a ha U hgeo σ)

theorem extendL2_coe (f : SectorSpace a.geometry σ) :
    extendL2 a ha U hgeo σ f =ᵐ[Contrib.BHYP.euclideanLaw (Direction a.q.N)]
      (flatAllowed a σ).indicator (fun x => f (unflatten a.q.N x)) :=
  MGX078.maskedPullback_coe _ _ f

theorem restrictL2_coe (f : Contrib.BHYP.EuclideanL2 (Direction a.q.N)) :
    restrictL2 a ha U hgeo σ f =ᵐ[sectorLaw a σ] fun x => f (flatten a.q.N x) := by
  unfold restrictL2
  simpa only [Set.indicator_univ] using
    MGX078.maskedPullback_coe (S := flatAllowed a σ) (a := flatten a.q.N) MeasurableSet.univ
      (by simpa only [Measure.restrict_univ] using
        flatten_restrict_preserving a ha U hgeo σ) f

theorem restrict_extendL2 (f : SectorSpace a.geometry σ) :
    restrictL2 a ha U hgeo σ (extendL2 a ha U hgeo σ f) = f := by
  apply Lp.ext
  have he := (flatten_restrict_preserving a ha U hgeo σ).quasiMeasurePreserving.ae
    (ae_restrict_of_ae (extendL2_coe a ha U hgeo σ f))
  filter_upwards [restrictL2_coe a ha U hgeo σ (extendL2 a ha U hgeo σ f), he,
    ae_restrict_mem (AMM18.native_colorAllowed_open a ha σ).measurableSet] with x hr he hx
  rw [hr, he, indicator_of_mem (show flatten a.q.N x ∈ flatAllowed a σ from by
    simpa only [flatAllowed, mem_preimage, flatten,
      ContinuousLinearEquiv.apply_symm_apply] using hx), flatten,
      ContinuousLinearEquiv.apply_symm_apply]

theorem extendL2_norm (f : SectorSpace a.geometry σ) :
    ‖extendL2 a ha U hgeo σ f‖ = ‖f‖ := by
  apply le_antisymm (MGX078.maskedPullback_norm_le (S := univ)
    (T := flatAllowed a σ) (a := unflatten a.q.N) _ _ f)
  have h := MGX078.maskedPullback_norm_le (S := flatAllowed a σ) (a := flatten a.q.N)
    MeasurableSet.univ
    (by simpa only [Measure.restrict_univ] using
      flatten_restrict_preserving a ha U hgeo σ) (extendL2 a ha U hgeo σ f)
  change ‖restrictL2 a ha U hgeo σ (extendL2 a ha U hgeo σ f)‖ ≤ _ at h
  rwa [restrict_extendL2] at h

def extendIsometry : SectorSpace a.geometry σ →ₗᵢ[ℂ] Contrib.BHYP.EuclideanL2 (Direction a.q.N) where
  toLinearMap := (extendL2 a ha U hgeo σ).toLinearMap
  norm_map' := extendL2_norm a ha U hgeo σ

theorem extendL2_supported (f : SectorSpace a.geometry σ) :
    Magnetic.Supported (Contrib.BHYP.euclideanLaw (Direction a.q.N)) (flatAllowed a σ)
      (extendL2 a ha U hgeo σ f) :=
  MGX078.maskedPullback_supported _ _ f

theorem extendL2_coe_flatten (f : SectorSpace a.geometry σ) :
    (fun x => extendL2 a ha U hgeo σ f (flatten a.q.N x)) =ᵐ[sectorLaw a σ] f := by
  have h := restrictL2_coe a ha U hgeo σ (extendL2 a ha U hgeo σ f)
  rw [restrict_extendL2] at h
  exact h.symm

theorem extend_toLp_congr (f : Start a.q.N → ℂ)
    (g : Contrib.BHYP.Euclidean (Direction a.q.N) → ℂ)
    (hf : MemLp f 2 (sectorLaw a σ))
    (hg : MemLp g 2 (Contrib.BHYP.euclideanLaw (Direction a.q.N)))
    (hz : ∀ x ∉ colorAllowed a.geometry σ, f x = 0)
    (hfg : ∀ x, g (flatten a.q.N x) = f x) :
    extendL2 a ha U hgeo σ (hf.toLp f) = hg.toLp g := by
  apply Lp.ext
  have ht := (unflatten_restrict_preserving a ha U hgeo σ).quasiMeasurePreserving.ae
    hf.coeFn_toLp
  rw [ae_restrict_iff' (flatAllowed_open a ha σ).measurableSet] at ht
  filter_upwards [extendL2_coe a ha U hgeo σ (hf.toLp f), ht, hg.coeFn_toLp]
    with x he ht hg
  rw [he, hg]
  have hback : g x = f (unflatten a.q.N x) := by
    simpa only [flatten, ContinuousLinearEquiv.symm_apply_apply] using
      hfg (unflatten a.q.N x)
  by_cases hx : x ∈ flatAllowed a σ
  · rw [indicator_of_mem hx, ht hx, hback]
  · rw [indicator_of_notMem hx, hback, hz _ hx]

end SFLean.Full.W.RESID310
