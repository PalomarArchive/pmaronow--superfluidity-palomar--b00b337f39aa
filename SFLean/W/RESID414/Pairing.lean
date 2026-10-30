module

public import SFLean.Full.Contrib.RESID414.Pairing
public import SFLean.W.RESID21.Bounds
public import SFLean.W.WSFK.Rows
public import SFLean.W.CMM06.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.RESID414

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Contrib.RESID414
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (Start)

theorem TorusSectorFieldStatement_of_pairing (hp : SectorPairingStatement) :
    SFLean.Full.Contrib.RESID4.TorusSectorFieldStatement := by
  intro hfk a ha W hW D hD σ F hF H hH hdom hform u hu
  let μ := sectorLaw a σ
  let k : Start a.q.N → Start a.q.N → ℝ :=
    fun X Y => (mixedFieldKernel a W u σ X Y).toReal
  let C := (RESID21.mixedBound a u σ).toReal
  let : IsFiniteMeasure μ := RESID21.sectorLaw_finite a σ
  have hk : Measurable (fun z : Start a.q.N × Start a.q.N => (k z.1 z.2 : ℂ)) :=
    Complex.measurable_ofReal.comp
      (AMM29.measurable_mixedFieldKernel a ha W hW u σ).ennreal_toReal
  have hb : ∀ z : Start a.q.N × Start a.q.N, ‖(k z.1 z.2 : ℂ)‖ ≤ C := by
    intro z
    dsimp [k, C]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (RESID21.mixedBound_ne_top a u σ)
      (RESID21.mixedFieldKernel_uniform_bound a W hW u hu.le σ z.1 z.2)
  have hF' : F = RESID322.sectorMultiplier a W hW σ := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [hF f, RESID322.sectorMultiplier_formula a W hW σ f] with X h₁ h₂
    exact h₁.trans h₂.symm
  apply WSFK.represents_of_bounded_pairings μ (heat H u) k hk C (fun x y => hb (x, y))
  intro f g
  exact ⟨CMM06.kernel_pairing_integrable μ k hk C hb f g,
    hp hfk a ha W hW D hD σ H hH hdom (by simpa [hF'] using hform) u hu f g⟩

end SFLean.Full.W.RESID414
