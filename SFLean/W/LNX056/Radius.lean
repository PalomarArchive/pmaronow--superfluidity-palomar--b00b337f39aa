module

public import SFLean.Full.NCRI.PhysicalNodes
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

noncomputable section

open Set
open SFLean.Full.NCRI

namespace SFLean.Full.W.LNX056

lemma distance_image_bddAbove (Ω : Set R3) (hΩ : Bornology.IsBounded Ω) (x₀ : R3) :
    BddAbove ((fun y => ‖y - x₀‖) '' Ω) := by
  obtain ⟨R, hR⟩ := hΩ.exists_norm_le
  refine ⟨R + ‖x₀‖, ?_⟩
  rintro r ⟨y, hy, rfl⟩
  exact (norm_sub_le y x₀).trans (add_le_add (hR y hy) le_rfl)

lemma exists_positive_distance (Ω : Set R3) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (x₀ : R3) : ∃ y ∈ Ω, 0 < ‖y - x₀‖ := by
  obtain ⟨y, hy⟩ := hne
  by_cases h : y = x₀
  · subst y
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hy
    have he : ‖e3‖ = 1 := by simp [e3]
    refine ⟨x₀ + (ε / 2) • e3, hball ?_, ?_⟩
    · simpa [Metric.mem_ball, dist_eq_norm, norm_smul, he, abs_of_pos hε] using
        (show ε / 2 < ε by linarith)
    · simpa [norm_smul, he, abs_of_pos hε] using (half_pos hε)
  · exact ⟨y, hy, norm_pos_iff.mpr (sub_ne_zero.mpr h)⟩

theorem RadiusStatement_holds : SFLean.Full.NCRI.RadiusStatement := by
  intro Ω hΩ x₀
  have hb := distance_image_bddAbove Ω hΩ.2.1 x₀
  have hbound : ∀ y ∈ Ω, ‖y - x₀‖ ≤ radius Ω x₀ := by
    intro y hy
    exact le_csSup hb ⟨y, hy, rfl⟩
  obtain ⟨y, hy, hpos⟩ := exists_positive_distance Ω hΩ.1 hΩ.2.2 x₀
  exact ⟨hpos.trans_le (hbound y hy), hbound⟩

end SFLean.Full.W.LNX056
