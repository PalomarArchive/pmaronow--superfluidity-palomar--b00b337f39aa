module

public import SFLean.Full.Contrib.AMM.OperatorLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.AMM24

open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Start)

def sectorLaw (a : Application) (σ : Assignment a.q.N (a.nstar + 1)) :
    Measure (Start a.q.N) :=
  a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ)

/-- Matrix kernel after averaging simultaneous position and color permutations. -/
def symmetricMixedKernel (a : Application) (W : R3 → ℝ) (u : ℝ)
    (σ τ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) : ℝ≥0∞ :=
  (a.q.N.factorial : ℝ≥0∞)⁻¹ *
    ∑ π : Equiv.Perm (Fin a.q.N),
      if (∀ i, τ i = σ (π i)) then
        mixedFieldKernel a W u σ X (fun i => Y (π.symm i)) else 0

def symmetricDiagonal (a : Application) (W : R3 → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ X, ∑ σ : Assignment a.q.N (a.nstar + 1),
    symmetricMixedKernel a W u σ σ X X
    ∂SFLean.Full.Thermal.Slab.positionLaw
      (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N

def halfSquare (a : Application) (W : R3 → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ∑ σ : Assignment a.q.N (a.nstar + 1),
    ∫⁻ X, ∑ τ : Assignment a.q.N (a.nstar + 1),
      ∫⁻ Y, ENNReal.ofReal
        (‖((symmetricMixedKernel a W u σ τ X Y).toReal : ℂ)‖ ^ 2)
        ∂sectorLaw a τ ∂sectorLaw a σ

/-- Rows are vectors on the fixed symmetric colored carrier. -/
def HalfRowsLinked (a : Application) (W : R3 → ℝ) (u : ℝ)
    (r : Assignment a.q.N (a.nstar + 1) → Start a.q.N → Colored a) : Prop :=
  ∀ σ X τ, ∀ᵐ Y ∂sectorLaw a τ,
    ((colorInclusion a) (r σ X) τ) Y =
      ((symmetricMixedKernel a W u σ τ X Y).toReal : ℂ)

/-- Weighted native FK and restriction to the simultaneous symmetric carrier,
at the one positive half-time needed by the loop calculation. -/
def TiltedHalfKernelStatement : Prop :=
  SFLean.Full.Contrib.SUPT.ScalarFKStatement →
    ∀ a : Application, a.Valid →
    SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry (field a) →
    ∀ M : ColorMaps a, MapsLinked a M →
    ∀ D : SFLean.Full.Fix2.SAND.SectorData (d := 3) a.pathJob.geometry,
    SFLean.Full.Fix2.SAND.PathDirichletLinked a.pathJob D.K →
    ∀ (J : Type) [Countable J] (K L : Hamiltonian (Colored a) J),
    ColorHeatLinked a D K → ∀ G, GradientLinked a G → HeatRegular L →
    TiltedForm K L M.A G (SFLean.Full.Thermal.Slab.delta
      (SFLean.Full.Contrib.SUPT.native a.q)) →
    ∃ r : Assignment a.q.N (a.nstar + 1) → Start a.q.N → Colored a,
      HalfRowsLinked a (field a)
        (SFLean.Full.Thermal.Slab.beta (SFLean.Full.Contrib.SUPT.native a.q) / 2) r ∧
      ∀ f σ, ∀ᵐ X ∂sectorLaw a σ,
        inner ℂ (r σ X) f =
          ((colorInclusion a)
            (heat L (SFLean.Full.Thermal.Slab.beta
              (SFLean.Full.Contrib.SUPT.native a.q) / 2) f) σ) X

/-- Brownian bridge splitting with the finite simultaneous symmetrizer.
This statement contains no spectral operator or spectral trace. -/
def MixedHalfConvolutionStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ W : R3 → ℝ,
    SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry W →
    symmetricDiagonal a W
      (SFLean.Full.Thermal.Slab.beta (SFLean.Full.Contrib.SUPT.native a.q)) =
      halfSquare a W
        (SFLean.Full.Thermal.Slab.beta (SFLean.Full.Contrib.SUPT.native a.q) / 2)

end SFLean.Full.Contrib.AMM24
