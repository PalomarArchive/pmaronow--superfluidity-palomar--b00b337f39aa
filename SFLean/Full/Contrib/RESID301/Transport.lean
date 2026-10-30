module

public import SFLean.Full.Contrib.RESID301.Energy
public import SFLean.W.CFD23.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID301
open Thermal.Energy CFD

def averagedCoordinateKernel (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (t : Defs.Paths.Duration) (X Y : Config J) : ℂ :=
  (((J.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin J),
    (BHYP.euclideanKernel (Direction J) (fun _ => 1)
      (SFLean.Full.W.CFD23.coordinateDomain q (radius (energy q)) J)
      (SFLean.Full.W.CFD23.coordinateField J (fieldOnCell W)) t
      (SFLean.Full.W.DEDUP01.configAmbient J X)
      (SFLean.Full.W.DEDUP01.configAmbient J (fun i => Y (π i)))).re : ℝ) : ℂ)

abbrev nativeDomain (q : SUPC.Job) (J : ℕ) :=
  SFLean.Full.W.THW007.hilbertForm (energy q).geometry (radius (energy q)) J

abbrev nativeSpace (q : SUPC.Job) (J : ℕ) :=
  Operators.physicalSpace (nativeDomain q J : Set (SFLean.Full.W.THW007.HilbertJet (energy q).geometry J))

/-- Transport the labelled compact-smooth energy characterization through native
coordinates and the symmetric projection. The source kernel is fixed. -/
def NativeFieldFormTransportStatement : Prop :=
  ContainerCoreStatement → ∀ q : SUPC.Job, parametersValid (energy q) →
    ∀ J, 0 < J → J ≤ (energy q).N →
    nonzeroSector (energy q).geometry (radius (energy q)) J →
    ∀ W, Thermal.Slab.boundedField (physical (energy q)).geometry W →
    ∀ M : ℝ, 0 ≤ M →
    BHYP.KernelEnergyStatement (BHYP.euclideanLaw (Direction J))
      (BHYP.euclideanFormDomain (Direction J)
        (SFLean.Full.W.CFD23.coordinateDomain q (radius (energy q)) J))
      (BHYP.scalarForm (BHYP.euclideanLaw (Direction J)) (fun _ => 1)
        (SFLean.Full.W.CFD23.coordinateField J (fieldOnCell W)))
      (BHYP.euclideanKernel (Direction J) (fun _ => 1)
        (SFLean.Full.W.CFD23.coordinateDomain q (radius (energy q)) J)
        (SFLean.Full.W.CFD23.coordinateField J (fieldOnCell W))) M →
    ∃ P : ℝ → nativeSpace q J →L[ℂ] nativeSpace q J,
      FormEnergyFamily (H := Scalar (energy q).geometry J) (ι := Direction J)
        (nativeDomain q J : Set _)
        (fun u => fieldEnergy (fieldOnCell W) (SFLean.Full.W.THW007.jetEquiv (energy q).geometry J u))
        P M ∧
      ∀ t : Defs.Paths.Duration, ∀ f : nativeSpace q J,
        ∀ᵐ X ∂configLaw (energy q).geometry J,
          Integrable (fun Y => averagedCoordinateKernel q J W t X Y * (f.val Y))
            (configLaw (energy q).geometry J) ∧
          (P t.val f).val X =
            ∫ Y, averagedCoordinateKernel q J W t X Y * f.val Y
              ∂configLaw (energy q).geometry J

end SFLean.Full.Contrib.RESID301
