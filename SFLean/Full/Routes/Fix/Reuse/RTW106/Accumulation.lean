module

-- Reused proof work from RTW106.
public import SFLean.Full.Routes.Fix.Reuse.RTW106.SpliceCosts

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW106

open SFLean.Full.Routes

theorem accumulation_from_total_bounds (hclosure : AreaClosureStatement)
    (hnominal : AreaNominalAreaStatement)
    (hlength : ∀ H, 2 ^ 14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω →
      (areaCorrected H x B ω).length ≤
        (polygon H x ω).length + 104 * componentCost B (polygon H x ω))
    (harea : ∀ H, 2 ^ 14 ≤ H → ∀ x B (ω : AreaSeed H), areaPass H x B ω →
      |area (areaCorrected H x B ω) - area (polygon H x ω)| ≤
        256 * componentCost B (polygon H x ω)) :
    AreaCorrectedLengthStatement ∧ AreaCorrectedAreaStatement := by
  constructor
  · intro H hH x B ω hp
    have hc := componentCost_le_budget hp.1
    have hn := (hclosure H hH x ω).2.1
    have hl := hlength H hH x B ω hp
    omega
  · intro H hH x B ω hp
    have hc : (componentCost B (polygon H x ω) : ℝ) ≤ (H / 64 : ℕ) := by
      exact_mod_cast componentCost_le_budget hp.1
    have he := harea H hH x B ω hp
    apply area_terminal_bound (H / 64) (by norm_num at hH; omega)
      (area (polygon H x ω)) (area (areaCorrected H x B ω))
      (hnominal H hH x ω)
    linarith

end SFLean.Full.Routes.Fix.Reuse.RTW106
