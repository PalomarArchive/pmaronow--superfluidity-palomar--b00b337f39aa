module

public import SFLean.W.RESID214.Sandwich

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.RESID214
open SFLean.Full.W.ACAL43

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem finiteProfile_weighted_integral {k : ℕ} {G : α → ℝ}
    (hG : Measurable G) (a : Fin k → ℝ) (ha : Function.Injective a)
    (hcover : range G ⊆ range a) (H : ℝ → ℂ) {f : α → ℂ} (hf : Integrable f μ) :
    Integrable (fun x => H (G x) * f x) μ ∧
      (∫ x, H (G x) * f x ∂μ) =
        ∑ i, H (a i) * ∫ x in profileCell G a i, f x ∂μ := by
  classical
  have hc (i : Fin k) := profileCell_measurable hG a i
  have hi (i : Fin k) : Integrable
      ((profileCell G a i).indicator (fun x => H (a i) * f x)) μ :=
    (hf.const_mul _).indicator (hc i)
  have he : (fun x => H (G x) * f x) =
      fun x => ∑ i, (profileCell G a i).indicator (fun x => H (a i) * f x) x := by
    funext x
    obtain ⟨i, hi⟩ := hcover ⟨x, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp [profileCell, hi]
    · intro j _ hji
      have hj : G x ≠ a j := fun hj => hji (ha (hj.symm.trans hi.symm))
      simp [profileCell, hj]
    · simp
  constructor
  · rw [he]
    exact integrable_finsetSum _ (fun i _ => hi i)
  · rw [he, integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (hc i), integral_const_mul]

theorem finiteProfile_integral {k : ℕ} {G : α → ℝ}
    (hG : Measurable G) (a : Fin k → ℝ) (ha : Function.Injective a)
    (hcover : range G ⊆ range a) {f : α → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ i, ∫ x in profileCell G a i, f x ∂μ := by
  simpa only [one_mul] using
    (finiteProfile_weighted_integral hG a ha hcover (fun _ => 1) hf).2

end SFLean.Full.W.RESID214
