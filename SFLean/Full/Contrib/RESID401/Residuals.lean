module

public import SFLean.Full.Contrib.RESID4.Native

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.RESID401
open Thermal.Energy CFD RESID301

/-- The coordinate source, before restriction to the symmetric carrier. -/
abbrev CoordinateSource (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ) (M : ℝ) :=
  BHYP.KernelEnergyStatement (BHYP.euclideanLaw (Direction J))
    (BHYP.euclideanFormDomain (Direction J)
      (SFLean.Full.W.CFD23.coordinateDomain q (radius (energy q)) J))
    (BHYP.scalarForm (BHYP.euclideanLaw (Direction J)) (fun _ => 1)
      (SFLean.Full.W.CFD23.coordinateField J (fieldOnCell W)))
    (BHYP.euclideanKernel (Direction J) (fun _ => 1)
      (SFLean.Full.W.CFD23.coordinateDomain q (radius (energy q)) J)
      (SFLean.Full.W.CFD23.coordinateField J (fieldOnCell W))) M

/-- Restriction of the source energy family to the native symmetric form. -/
def NativeFamilyStatement : Prop :=
  ContainerCoreStatement → ∀ q : SUPC.Job, parametersValid (energy q) →
    ∀ J, 0 < J → J ≤ (energy q).N →
    nonzeroSector (energy q).geometry (radius (energy q)) J →
    ∀ W, Thermal.Slab.boundedField (physical (energy q)).geometry W →
    ∀ M : ℝ, 0 ≤ M → CoordinateSource q J W M →
    ∃ P : ℝ → nativeSpace q J →L[ℂ] nativeSpace q J,
      FormEnergyFamily (H := Scalar (energy q).geometry J) (ι := Direction J)
        (nativeDomain q J : Set _)
        (fun u => fieldEnergy (fieldOnCell W) (SFLean.Full.W.THW007.jetEquiv (energy q).geometry J u)) P M

/-- Identification of any native energy family with the fixed averaged rows. -/
def NativeRowActionStatement : Prop :=
  ContainerCoreStatement → ∀ q : SUPC.Job, parametersValid (energy q) →
    ∀ J, 0 < J → J ≤ (energy q).N →
    nonzeroSector (energy q).geometry (radius (energy q)) J →
    ∀ W, Thermal.Slab.boundedField (physical (energy q)).geometry W →
    ∀ M : ℝ, 0 ≤ M → CoordinateSource q J W M →
    ∀ P : ℝ → nativeSpace q J →L[ℂ] nativeSpace q J,
      FormEnergyFamily (H := Scalar (energy q).geometry J) (ι := Direction J)
        (nativeDomain q J : Set _)
        (fun u => fieldEnergy (fieldOnCell W) (SFLean.Full.W.THW007.jetEquiv (energy q).geometry J u)) P M →
      ∀ t : Defs.Paths.Duration, ∀ f : nativeSpace q J,
        ∀ᵐ X ∂configLaw (energy q).geometry J,
          Integrable (fun Y => averagedCoordinateKernel q J W t X Y * (f.val Y))
            (configLaw (energy q).geometry J) ∧
          (P t.val f).val X =
            ∫ Y, averagedCoordinateKernel q J W t X Y * f.val Y
              ∂configLaw (energy q).geometry J

end SFLean.Full.Contrib.RESID401
