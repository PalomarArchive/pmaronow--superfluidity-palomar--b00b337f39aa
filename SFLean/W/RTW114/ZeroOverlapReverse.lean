module

public import SFLean.W.RTW114.Localization

@[expose] public section

namespace SFLean.Full.W.RTW114

open SFLean.Full.Routes
open scoped Classical

theorem baseline_agreement_at_zero {K R Rc : ℕ} {P Q : List (Cell K)}
    {r s : Set (Cell K) → Option (List (Cell K))}
    (hctx : stabilityContext P Q r s R Rc) {V B₀ B₁ : Finset (Cell K)}
    (h₀ : B₀ ⊆ V) (h₁ : B₁ ⊆ V) (hA : overlap Rc V P Q = 0)
    (hch : (↑(symmDiff B₁ B₀) : Set (Cell K)) ⊆ near 1 (outputCells (s B₀))) :
    ∀ x ∈ explored B₀ P, x ∈ (B₀ : Set (Cell K)) ↔ x ∈ (B₁ : Set (Cell K)) := by
  intro x hxE
  have hnot : x ∉ symmDiff B₁ B₀ := by
    intro hxD
    have hxV : x ∈ V := by
      rcases Finset.mem_symmDiff.mp hxD with h | h
      · exact h₁ h.1
      · exact h₀ h.1
    have hxS := localization K P Q r s R Rc hctx V B₀ B₀ h₀ h₀
      x hxE hxV (hch hxD)
    have hempty : shared Rc V P Q = ∅ := Finset.card_eq_zero.mp hA
    simp only [hempty, Finset.notMem_empty] at hxS
  change x ∈ B₀ ↔ x ∈ B₁
  constructor
  · intro hx₀
    by_contra hx₁
    exact hnot (Finset.mem_symmDiff.mpr (Or.inr ⟨hx₀, hx₁⟩))
  · intro hx₁
    by_contra hx₀
    exact hnot (Finset.mem_symmDiff.mpr (Or.inl ⟨hx₁, hx₀⟩))

theorem ZeroOverlapReverseStatement_holds : SFLean.Full.Routes.ZeroOverlapReverseStatement := by
  intro K P Q r s R Rc hctx V B₀ B₁ B₂ γ γ' h₀ h₁ h₂ hA hch hout
  have hctx' : stabilityContext Q P s r R Rc := by
    rcases hctx with ⟨hK, hP, hQ, hPl, hQl, hr, hs, hRc⟩
    exact ⟨hK, hQ, hP, hQl, hPl, hs, hr, hRc⟩
  have hA' : overlap Rc V Q P = 0 := by
    simpa only [overlap, shared_swap Rc V Q P] using hA
  have hch₁ : (↑(symmDiff B₁ B₀) : Set (Cell K)) ⊆
      near 1 (outputCells (s B₀)) := by
    rw [hout.2]
    exact hch.1
  have hch₂ : (↑(symmDiff B₂ B₀) : Set (Cell K)) ⊆
      near 1 (outputCells (r B₀)) := by
    rw [hout.1]
    exact hch.2
  have hmP := metComponents_eq_of_explored_agreement
    (baseline_agreement_at_zero hctx h₀ h₁ hA hch₁)
  have hmQ := metComponents_eq_of_explored_agreement
    (baseline_agreement_at_zero hctx' h₀ h₂ hA' hch₂)
  rcases hctx with ⟨_, _, _, _, _, hr, hs, _⟩
  exact ⟨(hr.2.1 B₁ B₀ hmP).trans hout.1, (hs.2.1 B₂ B₀ hmQ).trans hout.2⟩

end SFLean.Full.W.RTW114
