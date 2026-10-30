module

public import SFLean.W.RTW080.Selection
public import SFLean.W.RTW080.AreaBound

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes
namespace SFLean.Full.W.RTW080

lemma length_weight_sum (s : ℝ) (cs : List (List Vertex)) :
    (cs.map fun c => s * (c.length : ℝ) / 4).sum =
      s * ((cs.map List.length).sum : ℝ) / 4 := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, mul_add, add_div]

lemma largeAreaCycle : SFLean.Full.Routes.LargeAreaCycleStatement := by
  intro P hP hpos
  have hne : cycles P ≠ [] := by
    intro hnil
    have he := area_cycles P hP
    simp only [hnil, List.map_nil, List.sum_nil] at he
    linarith
  obtain ⟨m, hm, hmax⟩ := list_maximizer area (cycles P) hne
  have hM : 0 < area m := by
    by_contra hM
    have hsum : ((cycles P).map area).sum ≤ 0 := by
      have hle : ((cycles P).map area).sum ≤ ((cycles P).map fun _ => (0 : ℝ)).sum := by
        apply List.sum_le_sum
        intro c hc
        exact (hmax c hc).trans (le_of_not_gt hM)
      simpa using hle
    rw [← area_cycles P hP] at hsum
    linarith
  let s := Real.sqrt (area m)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hcycle_bound : ∀ c ∈ cycles P, area c ≤ s * (c.length : ℝ) / 4 := by
    intro c hc
    by_cases hA : 0 < area c
    · have hcl := (cycles_facts P hP).2.1 c hc
      have hi := (le_abs_self (area c)).trans (area_isoperimetric c hcl.1)
      have hm₁ : area c * area c ≤ area m * area c :=
        mul_le_mul_of_nonneg_right (hmax c hc) hA.le
      have hm₂ : area m * area c ≤ area m * ((c.length : ℝ)^2/16) :=
        mul_le_mul_of_nonneg_left hi hM.le
      have heq : area m * ((c.length : ℝ)^2/16) = (s * (c.length : ℝ)/4)^2 := by
        dsimp [s]
        rw [div_pow, mul_pow, Real.sq_sqrt hM.le]
        ring
      have hsq : (area c)^2 ≤ (s * (c.length : ℝ)/4)^2 := by
        calc
          (area c)^2 = area c * area c := sq _
          _ ≤ area m * ((c.length : ℝ)^2/16) := hm₁.trans hm₂
          _ = _ := heq
      exact (sq_le_sq₀ hA.le (by positivity)).mp hsq
    · exact (le_of_not_gt hA).trans (by positivity)
  have hsum : area P ≤ s * (P.length : ℝ) / 4 := by
    calc
      area P = ((cycles P).map area).sum := area_cycles P hP
      _ ≤ ((cycles P).map fun c => s * (c.length : ℝ) / 4).sum := List.sum_le_sum hcycle_bound
      _ = s * (P.length : ℝ) / 4 := by
        rw [length_weight_sum, (cycles_facts P hP).2.2]
  have hPne : P ≠ [] := by
    intro he
    simp [he, area, edges] at hpos
  have hL : (0 : ℝ) < P.length := by exact_mod_cast List.length_pos_iff.mpr hPne
  refine ⟨m, hm, ?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
  have hsq := (sq_le_sq₀ hpos.le (show 0 ≤ s * (P.length : ℝ)/4 by positivity)).mpr hsum
  have heq : (s * (P.length : ℝ)/4)^2 = area m * (P.length : ℝ)^2/16 := by
    dsimp [s]
    rw [div_pow, mul_pow, Real.sq_sqrt hM.le]
    ring
  rw [heq] at hsq
  nlinarith

theorem AreaSelectionStatement_holds : SFLean.Full.Routes.AreaSelectionStatement :=
  areaSelection_of_large_cycle largeAreaCycle

end SFLean.Full.W.RTW080
