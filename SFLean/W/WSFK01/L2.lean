module

public import SFLean.W.WSFK.Law
public import SFLean.W.MGX078.Transport
public import SFLean.Full.Fix2.MAG.Closure

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.WSFK01
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT
open SFLean.Full.W.WSFK

def flattenMeasurable (N : ℕ) (L : Length) :
    Defs.Paths.Configuration N L ≃ᵐ Contrib.BHYP.Periodic (Direction N) L where
  toEquiv := (flatten N L).toEquiv
  measurable_toFun := measurable_flatten N L
  measurable_invFun := measurable_unflatten N L

variable {N C : ℕ} {L : Length} (B : ColorGeometry (Torus L) N C)
  (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L)) (σ : Assignment N C)

include hgeometry

theorem unflatten_preserving :
    MeasurePreserving (flatten N L).symm
      (Contrib.BHYP.periodicLaw (Direction N) L) B.law :=
  MeasurePreserving.symm (flattenMeasurable N L) (flatten_preserving B hgeometry)

theorem unflatten_restrict_preserving :
    MeasurePreserving (flatten N L).symm
      ((Contrib.BHYP.periodicLaw (Direction N) L).restrict (flatAllowed B σ))
      (B.law.restrict (colorAllowed B σ)) :=
  (unflatten_preserving B hgeometry).restrict_preimage
    (colorAllowed_open B hgeometry σ).measurableSet

theorem flatten_restrict_preserving :
    MeasurePreserving (flatten N L)
      (B.law.restrict (colorAllowed B σ))
      ((Contrib.BHYP.periodicLaw (Direction N) L).restrict (flatAllowed B σ)) :=
  MeasurePreserving.symm (flattenMeasurable N L).symm
    (unflatten_restrict_preserving B hgeometry σ)

def extendL2 : SectorSpace B σ →L[ℂ] Contrib.BHYP.PeriodicL2 (Direction N) L :=
  MGX078.maskedPullback (S := univ) (T := flatAllowed B σ)
    (a := (flatten N L).symm)
    ((colorAllowed_open B hgeometry σ).preimage (flatten N L).symm.continuous).measurableSet
    (by simpa only [Measure.restrict_univ] using
      unflatten_restrict_preserving B hgeometry σ)

def restrictL2 : Contrib.BHYP.PeriodicL2 (Direction N) L →L[ℂ] SectorSpace B σ :=
  MGX078.maskedPullback (S := flatAllowed B σ) (a := flatten N L) MeasurableSet.univ
    (by simpa only [Measure.restrict_univ] using
      flatten_restrict_preserving B hgeometry σ)

theorem extendL2_coe (f : SectorSpace B σ) :
    extendL2 B hgeometry σ f =ᵐ[Contrib.BHYP.periodicLaw (Direction N) L]
      (flatAllowed B σ).indicator (fun x => f ((flatten N L).symm x)) :=
  by
  unfold extendL2
  exact MGX078.maskedPullback_coe _ _ f

theorem restrictL2_coe (f : Contrib.BHYP.PeriodicL2 (Direction N) L) :
    restrictL2 B hgeometry σ f =ᵐ[B.law.restrict (colorAllowed B σ)]
      fun x => f (flatten N L x) := by
  unfold restrictL2
  simpa only [Set.indicator_univ] using
    MGX078.maskedPullback_coe (S := flatAllowed B σ) (a := flatten N L) MeasurableSet.univ
      (by simpa only [Measure.restrict_univ] using
        flatten_restrict_preserving B hgeometry σ) f

theorem restrict_extendL2 (f : SectorSpace B σ) :
    restrictL2 B hgeometry σ (extendL2 B hgeometry σ f) = f := by
  apply Lp.ext
  have he := (flatten_restrict_preserving B hgeometry σ).quasiMeasurePreserving.ae
    (ae_restrict_of_ae (extendL2_coe B hgeometry σ f))
  filter_upwards [restrictL2_coe B hgeometry σ (extendL2 B hgeometry σ f), he,
    ae_restrict_mem (colorAllowed_open B hgeometry σ).measurableSet] with x hr he hx
  rw [hr, he, indicator_of_mem (show flatten N L x ∈ flatAllowed B σ from by
    simpa only [flatAllowed, mem_preimage, Homeomorph.symm_apply_apply] using hx),
    Homeomorph.symm_apply_apply]

theorem extendL2_norm (f : SectorSpace B σ) : ‖extendL2 B hgeometry σ f‖ = ‖f‖ := by
  apply le_antisymm (MGX078.maskedPullback_norm_le (S := univ)
    (T := flatAllowed B σ) (a := (flatten N L).symm) _ _ f)
  have h := MGX078.maskedPullback_norm_le (S := flatAllowed B σ) (a := flatten N L) MeasurableSet.univ
    (by simpa only [Measure.restrict_univ] using
      flatten_restrict_preserving B hgeometry σ) (extendL2 B hgeometry σ f)
  change ‖restrictL2 B hgeometry σ (extendL2 B hgeometry σ f)‖ ≤ _ at h
  rwa [restrict_extendL2] at h

def extendIsometry : SectorSpace B σ →ₗᵢ[ℂ] Contrib.BHYP.PeriodicL2 (Direction N) L where
  toLinearMap := (extendL2 B hgeometry σ).toLinearMap
  norm_map' := extendL2_norm B hgeometry σ

theorem extendL2_supported (f : SectorSpace B σ) :
    Magnetic.Supported (Contrib.BHYP.periodicLaw (Direction N) L) (flatAllowed B σ)
      (extendL2 B hgeometry σ f) :=
  by
  unfold extendL2
  exact MGX078.maskedPullback_supported _ _ f

theorem extend_restrictL2 (f : Contrib.BHYP.PeriodicL2 (Direction N) L)
    (hf : Magnetic.Supported (Contrib.BHYP.periodicLaw (Direction N) L)
      (flatAllowed B σ) f) :
    extendL2 B hgeometry σ (restrictL2 B hgeometry σ f) = f := by
  apply Lp.ext
  have hr := (unflatten_restrict_preserving B hgeometry σ).quasiMeasurePreserving.ae
    (restrictL2_coe B hgeometry σ f)
  have hG : MeasurableSet (flatAllowed B σ) :=
    ((colorAllowed_open B hgeometry σ).preimage (flatten N L).symm.continuous).measurableSet
  rw [ae_restrict_iff' hG]
    at hr
  filter_upwards [extendL2_coe B hgeometry σ (restrictL2 B hgeometry σ f), hr, hf]
    with x he hr hz
  by_cases hx : x ∈ flatAllowed B σ
  · rw [he, indicator_of_mem hx, hr hx, Homeomorph.apply_symm_apply]
  · rw [he, indicator_of_notMem hx, hz hx]

theorem extendL2_toLp {f : Defs.Paths.Configuration N L → ℂ}
    (hf : MemLp f 2 (B.law.restrict (colorAllowed B σ)))
    (hg : MemLp (fun x => f ((flatten N L).symm x)) 2
      (Contrib.BHYP.periodicLaw (Direction N) L))
    (hs : ∀ x ∉ colorAllowed B σ, f x = 0) :
    extendL2 B hgeometry σ (hf.toLp f) = hg.toLp _ := by
  apply Lp.ext
  have ht := (unflatten_restrict_preserving B hgeometry σ).quasiMeasurePreserving.ae
    hf.coeFn_toLp
  have hG : MeasurableSet (flatAllowed B σ) :=
    ((colorAllowed_open B hgeometry σ).preimage (flatten N L).symm.continuous).measurableSet
  rw [ae_restrict_iff' hG]
    at ht
  filter_upwards [extendL2_coe B hgeometry σ (hf.toLp f), hg.coeFn_toLp, ht]
    with x he hg ht
  rw [he, hg]
  by_cases hx : x ∈ flatAllowed B σ
  · rw [indicator_of_mem hx, ht hx]
  · rw [indicator_of_notMem hx, hs _ hx]

end SFLean.Full.W.WSFK01
