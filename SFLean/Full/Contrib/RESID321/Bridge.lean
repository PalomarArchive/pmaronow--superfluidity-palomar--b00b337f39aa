module

public import SFLean.Full.Contrib.RESID202.Modes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID321
open SFLean.Full.Thermal.Energy

/-- The open periodic part of the region; containers keep the supplied region. -/
def nativeRegion (g : Geometry) (O : Set Point) : Set Point :=
  match g with
  | .torus L => interior {x | ∀ z : Fin 3 → ℤ,
      (fun c => x c + L.val * (z c : ℝ)) ∈ O}
  | .container _ => O

/-- The literal off-diagonal surviving bridge mass, with every endpoint lift. -/
def killedKernelMass (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (x y : Point) : ℝ≥0∞ :=
  match g with
  | .torus L => ∑' k : Fin 3 → ℤ,
      SFLean.Full.Contrib.ACAL17.killedPointMass O s x
        (fun c => y c + L.val * (k c : ℝ))
  | .container U => SFLean.Full.Contrib.ACAL17.killedPointMass (U ∩ O) s x y

def halfTime (s : SFLean.Full.Defs.Paths.Duration) : SFLean.Full.Defs.Paths.Duration :=
  ⟨s.val / 2, half_pos s.property⟩

def nativeHalfMass (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (X Y : Config 1) : ℝ≥0∞ :=
  killedKernelMass g (nativeRegion g O) (halfTime s) (X 0) (Y 0)

/-- The finite real bridge representative. Finiteness is proved separately. -/
def nativeHalfRow (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (X Y : Config 1) : ℂ :=
  let m := nativeHalfMass g O s X Y
  if m = ⊤ then 0 else (m.toReal : ℂ)

/-- Nonnegative bridge concatenation, including row measurability.
The region is open and periodic in the torus branch. -/
def NativeBridgeHalfConvolutionStatement : Prop :=
  ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    ∀ s : SFLean.Full.Defs.Paths.Duration, ∀ᵐ X ∂configLaw g 1,
      AEMeasurable (nativeHalfMass g O s X) (configLaw g 1) ∧
      (∫⁻ Y, nativeHalfMass g O s X Y ^ 2 ∂configLaw g 1) =
        (physicalRegion g ∩ nativeRegion g O).indicator
          (SFLean.Full.Contrib.ACAL17.killedDiagonal g (nativeRegion g O) s) (X 0)

/-- A path-only half-time convolution and square-integrability task.
No spectrum or weak eigenvectors occur in this statement. -/
def NativeBridgeRowSquareStatement : Prop :=
  ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    ∀ s : SFLean.Full.Defs.Paths.Duration, ∀ᵐ X ∂configLaw g 1,
      MemLp (nativeHalfRow g O s X) 2 (configLaw g 1) ∧
      (∫⁻ Y, ENNReal.ofReal (‖nativeHalfRow g O s X Y‖ ^ 2) ∂configLaw g 1) =
        (physicalRegion g ∩ nativeRegion g O).indicator
          (SFLean.Full.Contrib.ACAL17.killedDiagonal g (nativeRegion g O) s) (X 0)

/-- The bridge heat action on one native weak eigenvector.
Neither an orthonormal family nor minmax levels are inputs. -/
def NativeBridgeEigenvectorStatement : Prop :=
  ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    ∀ (a : ℝ) (v : Jet g 1), v ∈ formDomain g 0 1 O true →
    (∀ w ∈ formDomain g 0 1 O true,
      (∑ p : Direction 1, inner ℂ (w.2 p) (v.2 p)) =
        (a : ℂ) * inner ℂ w.1 v.1) →
    ∀ s : SFLean.Full.Defs.Paths.Duration, ∀ᵐ X ∂configLaw g 1,
      ∀ hr : MemLp (nativeHalfRow g O s X) 2 (configLaw g 1),
        inner ℂ (hr.toLp (nativeHalfRow g O s X)) v.1 =
          (Real.exp (-(s.val / 2) * a) : ℂ) * v.1 X

end SFLean.Full.Contrib.RESID321
