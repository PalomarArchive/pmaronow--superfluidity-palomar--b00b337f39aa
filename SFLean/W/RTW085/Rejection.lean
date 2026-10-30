module

public import SFLean.W.RTW085.Numerical

@[expose] public section

noncomputable section

open MeasureTheory SFLean.Full.Routes
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW085

theorem windingRouter_ne_none_of_pass
    (hsel : WindingSelectionStatement) (hc : WindingCorrectedStatement)
    (K : ℕ) (hK : 20 ≤ K) (B : Set (Cell K)) (ω : WindingSeed K)
    (hp : windingPass K B ω) : windingRouter K B ω ≠ none := by
  have hh := hc K hK B ω hp
  obtain ⟨γ, hγ, _⟩ := hsel K (by omega) _ hh.1 (by simpa using hh.2.1 0)
  unfold windingPass at hp
  rw [windingRouter, ite_eq_left hp, hγ]
  exact Option.some_ne_none γ

theorem areaRouter_ne_none_of_pass
    (hsel : AreaSelectionStatement) (hc : AreaTotalCostStatement)
    (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex) (B : Set Vertex) (ω : AreaSeed H)
    (hp : areaPass H x B ω) : areaRouter H x B ω ≠ none := by
  have hn : 256 ≤ H/64 := by norm_num at hH; omega
  have hh := hc H hH x B ω hp
  obtain ⟨γ, hγ, _⟩ := hsel (H/64) hn _ hh.1 hh.2.2.1 hh.2.2.2
  unfold areaPass at hp
  rw [areaRouter, ite_eq_left hp, hγ]
  exact Option.some_ne_none γ

theorem RejectionAssemblyStatement_holds : RejectionAssemblyStatement := by
  intro hw hb ha hws has hwc hac
  obtain ⟨C, hC, hnum⟩ := RejectionNumericalStatement_holds
  refine ⟨24*C, by positivity, ?_, ?_⟩
  · intro K hK ω ν p hν hp hp' hr
    have hCp : 0 ≤ C*p := mul_nonneg hC hp
    have hn := hnum p hp hp'
    calc
      ν {B | windingRouter K {z | B z = true} ω = none}
          ≤ ν {B | ¬ windingPass K {z | B z = true} ω} := by
        apply measure_mono
        intro B hB hpass
        exact windingRouter_ne_none_of_pass hws hwc K hK _ ω hpass hB
      _ ≤ ENNReal.ofReal (3*(K : ℝ)*(729*p)^(K/20) +
          ∑' m : ℕ, (2*(m+1 : ℝ)-1)^3*(729*p)^(m+1)) :=
        hw K hK ω ν p hν hp hp' hr
      _ ≤ ENNReal.ofReal ((24*C)*p) := by
        apply ENNReal.ofReal_le_ofReal
        have hs := hn.1 K hK
        have ht := hn.2.2.2.2
        nlinarith
  · intro H hH x ω ν p hν hp hp' hr
    have hCp : 0 ≤ C*p := mul_nonneg hC hp
    have hn := hnum p hp hp'
    have hb' : ν {B | ¬ budgetOK (H/64) {z | B z = true} (polygon H x ω)} ≤
        ENNReal.ofReal (20*C*p) := by
      refine (hb H hH x ω ν p hν hp hp' hr).trans (ENNReal.ofReal_le_ofReal ?_)
      have ht := hn.2.2.2.1
      nlinarith
    have ha' : ν {B | ¬ anchorsOK H x ω {z | B z = true}} ≤
        ENNReal.ofReal (4*C*p) := by
      refine (ha H hH x ω ν p hν hp hp' hr).trans (ENNReal.ofReal_le_ofReal ?_)
      have ht := hn.2.2.2.2
      nlinarith
    calc
      ν {B | areaRouter H x {z | B z = true} ω = none}
          ≤ ν ({B | ¬ budgetOK (H/64) {z | B z = true} (polygon H x ω)} ∪
            {B | ¬ anchorsOK H x ω {z | B z = true}}) := by
        apply measure_mono
        intro B hB
        by_contra h
        have hpass : areaPass H x {z | B z = true} ω := by
          simpa only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, areaPass] using h
        exact areaRouter_ne_none_of_pass has hac H hH x _ ω hpass hB
      _ ≤ ν {B | ¬ budgetOK (H/64) {z | B z = true} (polygon H x ω)} +
          ν {B | ¬ anchorsOK H x ω {z | B z = true}} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (20*C*p) + ENNReal.ofReal (4*C*p) := add_le_add hb' ha'
      _ = ENNReal.ofReal ((24*C)*p) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end SFLean.Full.W.RTW085
