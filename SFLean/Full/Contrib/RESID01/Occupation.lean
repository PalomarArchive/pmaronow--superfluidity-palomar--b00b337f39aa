module

public import SFLean.Full.Contrib.ACAL19.HeatCompression
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SFLean.Full.Contrib.RESID01
open SFLean.Full.Thermal.Energy

def oneParticleLevel (g : Geometry) (O : Set Point) (a : ℝ) (k : ℕ) : EReal :=
  minmaxOn (formDomain g 0 1 O true) (fun u => a * kinetic u) k

abbrev Mode (g : Geometry) (O : Set Point) (a : ℝ) :=
  {k : ℕ // oneParticleLevel g O a k ≠ ⊤ ∧ oneParticleLevel g O a k ≠ ⊥}

abbrev Occupation (g : Geometry) (O : Set Point) (a : ℝ) (j : ℕ) :=
  {n : Mode g O a →₀ ℕ // n.sum (fun _ k => k) = j}

def occupationEnergy {g : Geometry} {O : Set Point} {a : ℝ} {j : ℕ}
    (n : Occupation g O a j) : ℝ :=
  n.val.sum (fun k m => (m : ℝ) * (oneParticleLevel g O a k.val).toReal)

/-- Occupation vectors and their Parseval and kinetic form identities on the
free native form domain. There is no heat or entropy conclusion here. -/
def BoseSpectralExpansionStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ g, geometryValid g → ∀ O : Set Point,
    IsOpen O → pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    ∀ j, 0 < j → ∃ b : Occupation g O a j → Scalar g j,
      Orthonormal ℂ b ∧ ∀ u : Jet g j, u ∈ formDomain g (-1) j O true →
        HasSum (fun n => ‖inner ℂ (b n) u.1‖ ^ 2) (‖u.1‖ ^ 2) ∧
        Summable (fun n => occupationEnergy n * ‖inner ℂ (b n) u.1‖ ^ 2) ∧
        (∑' n, occupationEnergy n * ‖inner ℂ (b n) u.1‖ ^ 2) ≤ a * kinetic u

end SFLean.Full.Contrib.RESID01
