module

public import SFLean.Statements.Normal.Model
public import Mathlib.Order.Filter.AtTopBot.Tendsto

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Theorem 1.1 import for the lower half of Corollary 1.4; edaf382. -/
noncomputable section
open Filter
open scoped Topology
namespace SFLean.Normal

/-- Theorem 1.1 (`thm:main-stiffness`), eventual form proposed in Phase 0.
Constants c0,c1,κT,α0 are parameters for the inter-target bridge. Reading: domain nonemptiness
is eventual. Positive density and L tending to infinity imply N tends to infinity.
The temperature scale is used within the introductory domain ρa³ < α0³. -/
def Thm11Statement (G : TorusGas) (c0 c1 κT α0 : ℝ) : Prop :=
  0 < c0 ∧ 0 < c1 ∧ ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ * a ^ 3 ≤ c0 →
    ∀ T, 0 < T → T < Tstar κT α0 a ρ →
    ∀ (N : ℕ → ℕ) (L : ℕ → ℝ), Tendsto L atTop atTop →
      Tendsto (fun k => rhoL (N k) (L k)) atTop (𝓝 ρ) →
      ∀ δ > 0, ∀ᶠ k in atTop, G.adm (N k) (L k) a ∧
        c1 * (ρ * a ^ 3) ^ (3 / 8 : ℝ) - δ ≤ G.fs (N k) (L k) a T

end SFLean.Normal
