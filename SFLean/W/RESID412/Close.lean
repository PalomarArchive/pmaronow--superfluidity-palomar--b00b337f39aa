module

public import SFLean.Full.Contrib.RESID412.Composition
public import SFLean.Full.Contrib.RESID4.Native
public import SFLean.W.RESID412.Regularity
public import SFLean.W.RESID412.Support
public import SFLean.W.RESID202.Density

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID412
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID321
open SFLean.Full.Contrib.RESID412 SFLean.Full.Contrib.ACAL17 SFLean.Full.Defs.Paths

theorem LocalBridgeConvolutionStatement_of_composition
    (hE : EuclideanBridgeCompositionStatement) (hT : PeriodicBridgeCompositionStatement) :
    SFLean.Full.Contrib.RESID4.LocalBridgeConvolutionStatement := by
  intro g hg O hO _hfinite s
  apply Filter.Eventually.of_forall
  intro X
  refine ⟨(nativeHalfMass_row_measurable g hg O hO s X).aemeasurable, ?_⟩
  let R := nativeRegion g O
  have hR : IsOpen R := RESID321.nativeRegion_isOpen g hO
  have hadd : addDuration (halfTime s) (halfTime s) = s := by
    apply Subtype.ext
    simp [addDuration, halfTime]
  have hcomp : (∫⁻ y, killedKernelMass g R (halfTime s) (X 0) y ^ 2 ∂pointLaw g) =
      killedKernelMass g R s (X 0) (X 0) := by
    cases g with
    | container U =>
        have h := hE (U ∩ R) (hg.1.1.inter hR) (halfTime s) (halfTime s) (X 0) (X 0)
        simpa only [killedKernelMass, pointLaw, pow_two, hadd] using h
    | torus L =>
        have hp : ∀ (k : Fin 3 → ℤ) (x : Point),
            (fun c => x c + L.val * (k c : ℝ)) ∈ R ↔ x ∈ R :=
          RESID321.nativeRegion_torus_shift_iff L O
        have h := hT L R hR hp (halfTime s) (halfTime s) (X 0) (X 0)
        simpa only [pow_two, hadd] using h
  change (∫⁻ Y, killedKernelMass g R (halfTime s) (X 0) (Y 0) ^ 2 ∂configLaw g 1) = _
  rw [RESID202.oneParticle_lintegral g
    (fun y => killedKernelMass g R (halfTime s) (X 0) y ^ 2), hcomp,
    RESID321.killedKernelMass_diagonal]
  by_cases hx : X 0 ∈ physicalRegion g ∩ R
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    rw [← RESID321.killedKernelMass_diagonal]
    exact killedKernelMass_zero_of_not_start g R s (X 0) (X 0) hx

end SFLean.Full.W.RESID412
