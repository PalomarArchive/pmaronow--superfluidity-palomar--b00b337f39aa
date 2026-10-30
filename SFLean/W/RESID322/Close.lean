module

public import SFLean.W.RESID322.Sectors

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace SFLean.Full.W.RESID322

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Contrib.RESID322
open SFLean.Full.Thermal.Sandwich

theorem halfTime_pos (a : Application) :
    0 < SFLean.Full.Contrib.RESID21.halfTime a := by
  change 0 < a.q.T.val⁻¹ / 2
  have := a.q.T.property
  positivity

theorem NativeTiltedHeatActionStatement_of_sectorFK
    (hsector : NativeSectorFieldFKStatement) :
    SFLean.Full.Contrib.RESID21.NativeTiltedHeatActionStatement := by
  intro hFK a ha hW M hM D hD J _ K L hK G hG hL hTilt
  obtain ⟨H, hreg, hdom, hpair⟩ := sector_spectra_exist a (field a) hW D hD
  intro f σ
  have hk := hsector hFK a ha (field a) hW D hD σ
    (sectorMultiplier a (field a) hW σ)
    (sectorMultiplier_formula a (field a) hW σ) (H σ) (hreg σ)
    (hdom σ) (hpair σ) (SFLean.Full.Contrib.RESID21.halfTime a) (halfTime_pos a)
  have he := tilted_heat_sector a hW M hM D H hreg hdom hpair K L hK G hG hL hTilt
    (SFLean.Full.Contrib.RESID21.halfTime a) (halfTime_pos a).le f σ
  rw [he]
  filter_upwards [hk.2 (colorInclusion a f σ)] with X hX
  exact hX.2

end SFLean.Full.W.RESID322
