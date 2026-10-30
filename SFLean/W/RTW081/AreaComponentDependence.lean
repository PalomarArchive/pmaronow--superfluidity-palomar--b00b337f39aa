module

public import SFLean.W.RTW081.AreaSegments
public import SFLean.W.RTW081.Selection

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW081

theorem areaPass_iff {H : ℕ} {x : Vertex} {ω : AreaSeed H} {B B' : Set Vertex}
    (heq : metComponents B (polygon H x ω) = metComponents B' (polygon H x ω)) :
    areaPass H x B ω ↔ areaPass H x B' ω := by
  unfold areaPass budgetOK anchorsOK
  rw [heq]

theorem AreaComponentDependenceStatement_holds :
    SFLean.Full.Routes.AreaComponentDependenceStatement := by
  intro H hH x ω
  have hn : 0 < H/64 := by omega
  constructor
  · intro B B' heq
    have hpass := areaPass_iff heq
    by_cases hp : areaPass H x B ω
    · have hp' := hpass.mp hp
      have hcorrected := (areaCorrected_local hn x ω heq hp).1
      unfold areaPass at hp hp'
      unfold areaRouter
      rw [if_pos hp, if_pos hp', hcorrected]
    · have hp' : ¬ areaPass H x B' ω := mt hpass.mpr hp
      unfold areaPass at hp hp'
      unfold areaRouter
      rw [if_neg hp, if_neg hp']
  · intro B z hz
    by_cases hp : areaPass H x B ω
    · have hrouter : areaRouter H x B ω = selectArea (areaCorrected H x B ω) :=
        if_pos hp
      rw [hrouter] at hz
      have hcorrected := (areaCorrected_local hn x ω (B' := B) rfl hp).2
      exact supported_explored (hcorrected z (selectArea_subset _ hz))
    · have hrouter : areaRouter H x B ω = none := if_neg hp
      rw [hrouter] at hz
      simpa [outputCells, cells] using hz

end SFLean.Full.W.RTW081
