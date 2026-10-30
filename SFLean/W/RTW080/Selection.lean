module

public import SFLean.Full.Routes.RouterNodes
public import SFLean.W.RTW080.Cycles
public import Mathlib.Data.List.MinMax
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes
namespace SFLean.Full.W.RTW080

lemma area_selection_numerics (n : ℕ) (hn : 256 ≤ n) (L A : ℝ)
    (hL : 0 < L) (hLn : L ≤ 124 * n) (hA : 2 * (n : ℝ)^2 ≤ A) :
    (n : ℝ)^2 / 250 ≤ 16 * A^2 / L^2 := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : L^2 ≤ (124 * (n : ℝ))^2 := by nlinarith
  have hAsq : 4 * (n : ℝ)^4 ≤ A^2 := by nlinarith [sq_nonneg (A - 2 * (n : ℝ)^2)]
  apply (le_div_iff₀ (sq_pos_of_pos hL)).2
  nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ (n : ℝ)^2 / 250 by positivity)]

lemma list_maximizer {α : Type*} (f : α → ℝ) (l : List α) (hne : l ≠ []) :
    ∃ c ∈ l, ∀ d ∈ l, f d ≤ f c := by
  cases hm : l.argmax f with
  | none => exact (hne (List.argmax_eq_none.mp hm)).elim
  | some c =>
    exact ⟨c, List.argmax_mem hm, fun d hd => List.le_of_mem_argmax hd hm⟩

lemma areaSelection_of_large_cycle (hl : LargeAreaCycleStatement) : AreaSelectionStatement := by
  intro n hn P hP hlen harea
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < area P := by nlinarith
  have hPne : P ≠ [] := by
    intro he
    simp [he, area, edges] at hpos
  have hL : (0 : ℝ) < P.length := by
    exact_mod_cast List.length_pos_iff.mpr hPne
  obtain ⟨c₀, hc₀, hbound⟩ := hl P hP hpos
  have hnum : (n : ℝ)^2 / 250 ≤ area c₀ :=
    (area_selection_numerics n hn P.length (area P) hL
      (by exact_mod_cast hlen) harea).trans hbound
  have hpositive : ∃ c ∈ cycles P, 0 < area c :=
    ⟨c₀, hc₀, by nlinarith⟩
  obtain ⟨m, hm, hmax⟩ := list_maximizer area (cycles P) (by
    intro hnil
    simpa [hnil] using hc₀)
  have hex : ∃ c, (cycles P).find? (fun c => decide (∀ d ∈ cycles P, area d ≤ area c)) = some c := by
    cases he : (cycles P).find? (fun c => decide (∀ d ∈ cycles P, area d ≤ area c)) with
    | none =>
      have he' := List.find?_eq_none.mp he m hm
      simp only [decide_eq_true_eq] at he'
      exact (he' hmax).elim
    | some c => exact ⟨c, rfl⟩
  obtain ⟨c, he⟩ := hex
  have hc_mem := List.mem_of_find?_eq_some he
  have hc_max : ∀ d ∈ cycles P, area d ≤ area c := by
    simpa only [decide_eq_true_eq] using List.find?_some he
  obtain ⟨hcc, hcnd, hc₂, hcsub⟩ := (cycles_facts P hP).2.1 c hc_mem
  have hcpos : 0 < area c := lt_of_lt_of_le (by nlinarith : 0 < area c₀) (hc_max c₀ hc₀)
  have hc₃ : 3 ≤ c.length := by
    by_contra h
    have hc_eq : c.length = 2 := by omega
    have hz := area_length_two c hcc hc_eq
    linarith
  obtain ⟨hroute, hclen, hcells⟩ := canonical_route c hcc hcnd hc₃
  have hcle : c.length ≤ P.length := by
    rw [← (cycles_facts P hP).2.2]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) c.length (List.mem_map.mpr ⟨c, hc_mem, rfl⟩)
  refine ⟨canonical c, ?_, hroute, ?_, ?_, ?_⟩
  · simp only [selectArea, if_pos hpositive, he, Option.map_some]
  · exact hcells.subset.trans hcsub
  · omega
  · rw [area_canonical]
    exact hnum.trans (hc_max c₀ hc₀)

end SFLean.Full.W.RTW080
