module

public import SFLean.Full.Fix2.OP.RankOne

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace SFLean.Full.W.CFIX02

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem family_eq_series (K : Submodule ℂ H) (hK : IsClosed (K : Set H))
    (v : ℕ → H) (hspan : (Submodule.span ℂ (range v)).topologicalClosure = K)
    (hv : ∀ k, v k ∈ K) (ho : Orthonormal ℂ v) (w : ℕ → ℝ)
    (hsum : Summable (fun k => (w k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (v k)))
    (P : K →L[ℂ] K) (hP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (he : ∀ k, P ⟨v k, hv k⟩ = (w k : ℂ) • (⟨v k, hv k⟩ : K)) (f : K) :
    (P f : H) = (∑' k, (w k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (v k)) (f : H) := by
  apply Fix2.OP.eqOfClosedSpanCoefficients K v hspan _ _ (P f).property
    (Fix2.OP.rankOneSeriesMem K hK v hv w hsum f)
  intro k
  calc
    inner ℂ (v k) (P f : H) = inner ℂ (⟨v k, hv k⟩ : K) (P f) := rfl
    _ = inner ℂ (P ⟨v k, hv k⟩) f := (hP _ _).symm
    _ = (w k : ℂ) * inner ℂ (v k) (f : H) := by
      rw [he, inner_smul_left, Complex.conj_ofReal]
      rfl
    _ = inner ℂ (v k) ((∑' k, (w k : ℂ) •
        InnerProductSpace.rankOne ℂ (v k) (v k)) (f : H)) :=
      (Fix2.OP.rankOneSeriesCoefficient v ho w hsum k f).symm

end SFLean.Full.W.CFIX02
