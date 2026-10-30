module

public import SFLean.Full.Contrib.RESID4.Native
public import SFLean.Full.Thermal.Slab.ColoredTraces
public import SFLean.Full.Contrib.AFD.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID415
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID220

/-- The path model corresponding to the native geometry. -/
def pathGeometry : Geometry → SFLean.Full.Thermal.Slab.Geometry
  | .torus L => .torus L
  | .container U => .container {x | (fun c => x c) ∈ U}

/-- Read the native field in the physical cell along a lifted path. -/
def pathField (g : Geometry) (W : Point → ℝ) (x : SFLean.Full.Defs.Paths.R3) : ℝ :=
  W (fun c => SFLean.Full.Thermal.Slab.canonical (pathGeometry g) x c)

def bridgeKernel (g : Geometry) (r : ℝ) (j : ℕ) (W : Point → ℝ)
    (t : ℝ) (X Y : Config j) : ℝ≥0∞ :=
  SFLean.Full.Thermal.Slab.fieldKernel (pathGeometry g) j r t (pathField g W)
    (SFLean.Full.Contrib.AFD.configEquiv j X) (SFLean.Full.Contrib.AFD.configEquiv j Y)

/-- Native coordinate and form identification for the fixed killed bridge.
Finiteness, measurability, and absolute pairings are included at positive time. -/
def NativeBridgeSpectralRepresentationStatement : Prop :=
  SFLean.Full.Contrib.SUPT.ScalarFKStatement →
    ∀ g : Geometry, geometryValid g → ∀ r j W, 0 < r → 0 < j → boundedField W →
      ∀ (a : ℕ → ℝ) (v : ℕ → Jet g j), LabelledEigenfamily g r j W a v →
        ∀ t, 0 < t →
          (∀ᵐ Z ∂(configLaw g j).prod (configLaw g j), bridgeKernel g r j W t Z.1 Z.2 ≠ ⊤) ∧
          Measurable (fun Z : Config j × Config j => (bridgeKernel g r j W t Z.1 Z.2).toReal) ∧
          ∀ u w : Scalar g j,
            Integrable (fun Z : Config j × Config j => star (u Z.1) *
              ((bridgeKernel g r j W t Z.1 Z.2).toReal : ℂ) * w Z.2)
              ((configLaw g j).prod (configLaw g j)) ∧
            (∫ Z : Config j × Config j, star (u Z.1) *
              ((bridgeKernel g r j W t Z.1 Z.2).toReal : ℂ) * w Z.2
              ∂((configLaw g j).prod (configLaw g j))) =
              ∑' k, (Real.exp (-t * a k) : ℂ) * inner ℂ u (v k).1 * inner ℂ (v k).1 w

end SFLean.Full.Contrib.RESID415
