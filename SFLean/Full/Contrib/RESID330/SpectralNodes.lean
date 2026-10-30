module

public import SFLean.Full.Contrib.RESID3.PositiveHeat

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.RESID330
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID220

def heatFamily {g : Geometry} {j : ℕ} (a : ℕ → ℝ) (v : ℕ → Jet g j)
    (t : ℝ) : State g j :=
  ⟨fun k => Real.exp (-t * a k), v⟩

def spectralHeatKernel {g : Geometry} {j : ℕ} (a : ℕ → ℝ)
    (v : ℕ → Jet g j) (t : ℝ) (X Y : Config j) : ℂ :=
  stateKernel (heatFamily a v t) X Y

/-- Positive-time trace convergence, without a kernel assertion. -/
def LabelledHeatTraceSummabilityStatement : Prop :=
  ∀ g : Geometry, geometryValid g → ∀ r j W, 0 < r → 0 < j → boundedField W →
    ∀ (a : ℕ → ℝ) (v : ℕ → Jet g j), LabelledEigenfamily g r j W a v →
      ∀ t, 0 < t → Summable (fun k => Real.exp (-t * a k))

/-- The container part of positive-time trace convergence. -/
def ContainerLabelledHeatTraceSummabilityStatement : Prop :=
  ∀ U : Set Point, geometryValid (.container U) →
    ∀ r j W, 0 < r → 0 < j → boundedField W →
      ∀ (a : ℕ → ℝ) (v : ℕ → Jet (.container U) j),
        LabelledEigenfamily (.container U) r j W a v →
          ∀ t, 0 < t → Summable (fun k => Real.exp (-t * a k))

/-- Order and reality of the scalar spectral kernel, on the product law.
This is an order assertion only; it contains no integral representation. -/
def SpectralHeatKernelOrderStatement : Prop :=
  SUPT.ScalarFKStatement →
    ∀ g : Geometry, geometryValid g → ∀ r j W, 0 < r → 0 < j → boundedField W →
      ∀ (a : ℕ → ℝ) (v : ℕ → Jet g j), LabelledEigenfamily g r j W a v →
        ∀ t, 0 < t → Summable (fun k => Real.exp (-t * a k)) →
          ∀ᵐ Z ∂(configLaw g j).prod (configLaw g j),
            (spectralHeatKernel a v t Z.1 Z.2).im = 0 ∧
              0 ≤ (spectralHeatKernel a v t Z.1 Z.2).re

end SFLean.Full.Contrib.RESID330
