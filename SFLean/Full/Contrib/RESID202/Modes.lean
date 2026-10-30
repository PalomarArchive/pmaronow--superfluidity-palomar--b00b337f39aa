module

public import SFLean.Full.Contrib.ACAL17.BridgeTrace
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID202
open SFLean.Full.Thermal.Energy

/-- Normalized native weak modes, with their exact unscaled minmax levels. -/
def OneParticleModes (g : Geometry) (O : Set Point) (e : ℕ → ℝ)
    (u : ℕ → Jet g 1) : Prop :=
  Orthonormal ℂ (fun k => (u k).1) ∧
  (∀ k, minmaxOn (formDomain g 0 1 O true) kinetic k = (e k : EReal)) ∧
  ∀ k, u k ∈ formDomain g 0 1 O true ∧
    ∀ v ∈ formDomain g 0 1 O true,
      (∑ p : Direction 1, inner ℂ (v.2 p) ((u k).2 p)) =
        (e k : ℂ) * inner ℂ v.1 (u k).1

/-- The unnormalized positive spectral density at positive time. -/
def modeDensity (g : Geometry) (e : ℕ → ℝ) (u : ℕ → Jet g 1)
    (s : SFLean.Full.Defs.Paths.Duration) (X : Config 1) : ℝ≥0∞ :=
  ∑' k, heatWeight s.val⁻¹ (e k : EReal) * ENNReal.ofReal (‖(u k).1 X‖ ^ 2)

/-- Compact native spectral resolution is needed only for a nonzero domain. -/
def OneParticleModeExistenceStatement : Prop :=
  ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    (∃ v ∈ formDomain g 0 1 O true, v ≠ 0) →
    ∃ e : ℕ → ℝ, ∃ u : ℕ → Jet g 1, OneParticleModes g O e u

/-- Local spectral density is dominated by the literal surviving bridge mass.
The spatial indicator retains the native region in the diagonal integral. -/
def OneParticleModeDiagonalStatement : Prop :=
  ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    ∀ (e : ℕ → ℝ) (u : ℕ → Jet g 1), OneParticleModes g O e u →
    ∀ s : SFLean.Full.Defs.Paths.Duration, ∀ᵐ X ∂configLaw g 1,
      modeDensity g e u s X ≤
        (physicalRegion g ∩ O).indicator
          (SFLean.Full.Contrib.ACAL17.killedDiagonal g O s) (X 0)

end SFLean.Full.Contrib.RESID202
