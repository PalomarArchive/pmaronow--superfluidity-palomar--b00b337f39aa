module

public import SFLean.W.FRONT08S.Core
public import SFLean.W.RESID321.Support
public import SFLean.W.SLW027.EndpointSupport

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SFLean.Full.W.FRONT08S
open SFLean.Full.Thermal.Energy
open SFLean.Full.Operators (physicalSpace)
open SFLean.Full.Contrib.RESID321
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320

/-- The support property extends from graph scalars to the closed carrier. -/
theorem local_carrier_zero_off_nativeRegion (g : Geometry) (O : Set Point)
    (hO : IsOpen O)
    (f : physicalSpace (localHilbertForm g O : Set (HilbertJet g 1))) :
    ∀ᵐ X ∂configLaw g 1, X 0 ∉ nativeRegion g O → (f : Scalar g 1) X = 0 := by
  have hmeas : MeasurableSet {X : Config 1 | X 0 ∈ nativeRegion g O} :=
    (RESID321.nativeRegion_isOpen g hO).measurableSet.preimage (measurable_pi_apply 0)
  have hc := RESID321.isClosed_ae_zero_off (configLaw g 1) _ hmeas
  have hf : (f : Scalar g 1) ∈ closure (localScalarCore g O : Set (Scalar g 1)) :=
    (le_of_eq (local_carrier_eq_core_closure g O)) f.property
  apply hc.closure_subset_iff.mpr ?_ hf
  rintro v ⟨u, hu, rfl⟩
  exact RESID321.smoothCore_scalar_zero_off_nativeRegion g O u hu

theorem killedPointMass_zero_left (R : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (x y : Point) (hx : x ∉ R) :
    SFLean.Full.Contrib.ACAL17.killedPointMass R s x y = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [SLW027.euclideanBridge_endpoints 1 s
    (fun _ => WithLp.toLp 2 x) (fun _ => WithLp.toLp 2 y)] with p hp hsurv
  apply hx
  have he : (fun c => p SFLean.Full.Defs.Paths.zeroTime 0 c) = x := by
    funext c
    exact congrArg (fun z : SFLean.Full.Defs.Paths.Start 1 => z 0 c) hp.1
  rw [← he]
  exact hsurv SFLean.Full.Defs.Paths.zeroTime

theorem nativeHalfRow_zero_off (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (X : Config 1)
    (hx : X 0 ∉ nativeRegion g O) : nativeHalfRow g O s X = 0 := by
  funext Y
  rw [RESID321.nativeHalfRow_eq]
  have hz : killedKernelMass g (nativeRegion g O) (halfTime s) (X 0) (Y 0) = 0 := by
    cases g with
    | torus L =>
      change (∑' k : Fin 3 → ℤ, _) = 0
      exact ENNReal.tsum_eq_zero.mpr fun k =>
        killedPointMass_zero_left _ _ _ _ hx
    | container U =>
      exact killedPointMass_zero_left _ _ _ _ (fun h => hx h.2)
  rw [hz]
  simp

/-- Both sides already vanish outside the native open region. -/
theorem local_rowAction_off_nativeRegion (g : Geometry) (O : Set Point)
    (hO : IsOpen O) (s : SFLean.Full.Defs.Paths.Duration)
    (T : physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) →L[ℂ]
      physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)))
    (f : physicalSpace (localHilbertForm g O : Set (HilbertJet g 1))) :
    ∀ᵐ X ∂configLaw g 1, X 0 ∉ nativeRegion g O →
      ∀ hr : MemLp (nativeHalfRow g O s X) 2 (configLaw g 1),
        inner ℂ (hr.toLp (nativeHalfRow g O s X)) (f : Scalar g 1) =
          (T f : Scalar g 1) X := by
  filter_upwards [local_carrier_zero_off_nativeRegion g O hO (T f)] with X hX hx
  intro hr
  have hz : hr.toLp (nativeHalfRow g O s X) = 0 := by
    simp only [nativeHalfRow_zero_off g O s X hx, MemLp.toLp_zero]
  rw [hz, inner_zero_left, hX hx]

theorem local_rowAction_of_core_on_nativeRegion (g : Geometry) (O : Set Point)
    (hO : IsOpen O) (s : SFLean.Full.Defs.Paths.Duration)
    (T : physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)) →L[ℂ]
      physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)))
    (hcore : ∀ f : physicalSpace (localHilbertForm g O : Set (HilbertJet g 1)),
      (f : Scalar g 1) ∈ localScalarCore g O →
      ∀ᵐ X ∂configLaw g 1, X 0 ∈ nativeRegion g O →
        ∀ hr : MemLp (nativeHalfRow g O s X) 2 (configLaw g 1),
          inner ℂ (hr.toLp (nativeHalfRow g O s X)) (f : Scalar g 1) =
            (T f : Scalar g 1) X)
    (f : physicalSpace (localHilbertForm g O : Set (HilbertJet g 1))) :
    ∀ᵐ X ∂configLaw g 1, ∀ hr : MemLp (nativeHalfRow g O s X) 2 (configLaw g 1),
      inner ℂ (hr.toLp (nativeHalfRow g O s X)) (f : Scalar g 1) =
        (T f : Scalar g 1) X := by
  apply local_rowAction_of_core g O (nativeHalfRow g O s) T ?_ f
  intro v hv
  filter_upwards [hcore v hv, local_rowAction_off_nativeRegion g O hO s T v]
    with X hX hY
  intro hr
  by_cases hx : X 0 ∈ nativeRegion g O
  · exact hX hx hr
  · exact hY hx hr

end SFLean.Full.W.FRONT08S
