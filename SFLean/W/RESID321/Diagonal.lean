module

public import SFLean.W.RESID321.Bessel
public import SFLean.W.RESID321.Bridge
public import SFLean.W.RESID321.RowSquare

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID321
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID202 SFLean.Full.Contrib.RESID321

theorem modeDensity_le_nativeDiagonal_of_bridge
    (hsquare : NativeBridgeRowSquareStatement)
    (haction : NativeBridgeEigenvectorStatement)
    (g : Geometry) (hg : geometryValid g) (O : Set Point) (hO : IsOpen O)
    (hfinite : pointLaw g (physicalRegion g ∩ O) ≠ ⊤)
    (e : ℕ → ℝ) (u : ℕ → Jet g 1)
    (hu : Orthonormal ℂ (fun k => (u k).1))
    (hweak : ∀ k, u k ∈ formDomain g 0 1 O true ∧
      ∀ v ∈ formDomain g 0 1 O true,
        (∑ p : Direction 1, inner ℂ (v.2 p) ((u k).2 p)) =
          (e k : ℂ) * inner ℂ v.1 (u k).1)
    (s : SFLean.Full.Defs.Paths.Duration) :
    ∀ᵐ X ∂configLaw g 1, modeDensity g e u s X ≤
      (physicalRegion g ∩ nativeRegion g O).indicator
        (SFLean.Full.Contrib.ACAL17.killedDiagonal g (nativeRegion g O) s) (X 0) := by
  have hc := fun k =>
    haction g hg O hO hfinite (e k) (u k) (hweak k).1 (hweak k).2 s
  filter_upwards [hsquare g hg O hO hfinite s, ae_all_iff.mpr hc] with X hX hcoeff
  obtain ⟨hr, hrow⟩ := hX
  exact (modeDensity_le_row_integral g e u hu s X (nativeHalfRow g O s X) hr
    (fun k => hcoeff k hr)).trans_eq hrow

theorem OneParticleModeDiagonalStatement_of_bridge_nodes
    (hsquare : NativeBridgeRowSquareStatement)
    (haction : NativeBridgeEigenvectorStatement) : OneParticleModeDiagonalStatement := by
  intro g hg O hO hfinite e u hu s
  filter_upwards [modeDensity_le_nativeDiagonal_of_bridge hsquare haction
    g hg O hO hfinite e u hu.1 hu.2.2 s] with X hX
  exact hX.trans (masked_nativeDiagonal_le g O s (X 0))

theorem OneParticleModeDiagonalStatement_of_convolution_and_action
    (hconv : NativeBridgeHalfConvolutionStatement)
    (haction : NativeBridgeEigenvectorStatement) : OneParticleModeDiagonalStatement :=
  OneParticleModeDiagonalStatement_of_bridge_nodes
    (NativeBridgeRowSquareStatement_of_convolution hconv) haction

end SFLean.Full.W.RESID321
