module

public import SFLean.W.RTW056.Measurability
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW056
open SFLean.Full.Routes

theorem pair_sum_le {a b : ℕ} {f : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ s ∈ ({a,b} : Finset ℕ), f s ≤ A) :
    (∑ s ∈ ({a,b} : Finset ℕ), f s) ≤ 2*A := by
  calc
    _ ≤ ∑ _s ∈ ({a,b} : Finset ℕ), A := Finset.sum_le_sum hf
    _ = (({a,b} : Finset ℕ).card : ℝ)*A := by simp
    _ ≤ 2*A := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_two) hA

theorem area_test_bounds (hp : AreaPointwiseTestsStatement)
    (H R Rc : ℕ) (hRc : 1 ≤ Rc) (hH : 2^14 ≤ H) (x : Vertex) (u : ℕ)
    (z : AreaSeed H × AreaSeed H) :
    (0 ≤ (areaTests H R Rc x).hard u z ∧ (areaTests H R Rc x).hard u z ≤ 1) ∧
    (0 ≤ (areaTests H R Rc x).soft u z ∧ (areaTests H R Rc x).soft u z ≤ 1) := by
  obtain ⟨hh,hs⟩ := (hp R Rc H hRc hH x z.2).1
  have hh' (y : Vertex) : 0 ≤ hardTest (R+3) (polygon H x z.2) y ∧
      hardTest (R+3) (polygon H x z.2) y ≤ 10*(2*(R:ℝ)+7) := by
    have h := hh y
    norm_num only [Nat.cast_add, Nat.cast_ofNat] at h
    exact ⟨h.1, by linarith [h.2]⟩
  have hhard : (∑ b : Fin 4, ∑ s ∈ ({u,H/64-u} : Finset ℕ),
      hardTest (R+3) (polygon H x z.2)
        (translate (areaRoot H x z.1) (areaBase H z.1 b s))) ≤ 80*(2*(R:ℝ)+7) := by
    calc
      _ ≤ ∑ _b : Fin 4, 2*(10*(2*(R:ℝ)+7)) :=
        Finset.sum_le_sum fun b _ => pair_sum_le (by positivity) (fun s _ => (hh' _).2)
      _ = _ := by simp; ring
  have hsoft : (∑ b : Fin 4, ∑ s ∈ ({u,H/64-u} : Finset ℕ),
      softTest Rc (polygon H x z.2)
        (translate (areaRoot H x z.1) (areaBase H z.1 b s))) ≤ 160*((Rc:ℝ)+1) := by
    calc
      _ ≤ ∑ _b : Fin 4, 2*(2*10*((Rc:ℝ)+1)) :=
        Finset.sum_le_sum fun b _ => pair_sum_le (by positivity) (fun s _ => (hs _).2)
      _ = _ := by simp; ring
  constructor
  · constructor
    · exact div_nonneg (Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun s _ => (hh' _).1) (by positivity)
    · exact (div_le_one (by positivity)).mpr hhard
  · constructor
    · exact div_nonneg (Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun s _ => (hs _).1) (by positivity)
    · exact (div_le_one (by positivity)).mpr hsoft

theorem area_test_integrable (hp : AreaPointwiseTestsStatement)
    (H R Rc : ℕ) (hRc : 1 ≤ Rc) (hH : 2^14 ≤ H) (x : Vertex) (u : ℕ) :
    Integrable ((areaTests H R Rc x).hard u) ((areaLaw H).prod (areaLaw H)) ∧
    Integrable ((areaTests H R Rc x).soft u) ((areaLaw H).prod (areaLaw H)) := by
  have := probability_areaLaw H
  have hm := measurable_area_tests H R Rc x u
  constructor
  · refine (integrable_const (1:ℝ)).mono'
      ((hm.1.mono (area_past_le H R Rc x u) le_rfl).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (area_test_bounds hp H R Rc hRc hH x u z).1.1]
      exact (area_test_bounds hp H R Rc hRc hH x u z).1.2
  · refine (integrable_const (1:ℝ)).mono'
      ((hm.2.mono (area_past_le H R Rc x u) le_rfl).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (area_test_bounds hp H R Rc hRc hH x u z).2.1]
      exact (area_test_bounds hp H R Rc hRc hH x u z).2.2

end SFLean.Full.W.RTW056
