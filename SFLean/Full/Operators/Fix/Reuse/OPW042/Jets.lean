module

public import SFLean.Full.Operators.Fix.Reuse.OPW042.FormBounds

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW042
open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

theorem selected_family (D : Set (FormJet H ι)) (q b)
    (h : ∃ u, IsMinmaxEigenfamily D q b u) :
    IsMinmaxEigenfamily D q b (spectralJets D q b) := by
  classical
  simp only [spectralJets, dif_pos h]
  exact h.choose_spec

theorem eigenvalue_diagonal (D : Set (FormJet H ι)) (q b u)
    (hp : FormPairLaws D b q) (he : IsMinmaxEigenfamily D q b u) (k : ℕ) :
    q (u k) = (minmax scalar D q k).toReal := by
  have hh := he.2.2.2.2.2 k (u k) (he.2.1 k)
  rw [hp.1 _ (he.2.1 k), inner_self_eq_one_of_norm_eq_one (he.2.2.1.norm_eq_one k),
    mul_one] at hh
  exact Complex.ofReal_injective hh

theorem eigenjet_bound (D : Set (FormJet H ι)) (q b u)
    (hc : IsClosedForm D q) (hp : FormPairLaws D b q)
    (he : IsMinmaxEigenfamily D q b u) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, ‖u k‖ ≤ C * (|(minmax scalar D q k).toReal| + 1) := by
  obtain ⟨c, A, B, hA, hB, h⟩ := hc.2.2.2
  refine ⟨A * (|c| + 1) + 1, by positivity, ?_⟩
  intro k
  have hn := (h (u k) (he.2.1 k)).2.1
  rw [eigenvalue_diagonal D q b u hp he k, he.2.2.1.norm_eq_one k] at hn
  simp only [one_pow, mul_one] at hn
  have hab := le_abs_self (minmax scalar D q k).toReal
  have hc' := le_abs_self c
  have hnorm : ‖u k‖ ≤ ‖u k‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖u k‖ - 1)]
  have hmul := mul_nonneg (abs_nonneg c) (abs_nonneg (minmax scalar D q k).toReal)
  nlinarith [abs_nonneg (minmax scalar D q k).toReal, mul_nonneg hA.le hmul, mul_nonneg hA.le (sub_nonneg.mpr hab),
    mul_nonneg hA.le (sub_nonneg.mpr hc')]

section Series
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem jet_series_summable (ev : ℕ → ℝ) (u : ℕ → E) (C : ℝ)
    (hC : 0 ≤ C) (hu : ∀ k, ‖u k‖ ≤ C * (|ev k| + 1))
    (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ k, ‖a k‖ ≤ M)
    (t : ℝ) (h0 : Summable (fun k => Real.exp (-t * ev k)))
    (h1 : Summable (fun k => |ev k| * Real.exp (-t * ev k))) :
    Summable (fun k => ((Real.exp (-t * ev k) : ℂ) * a k) • u k) := by
  apply ((h1.add h0).mul_left (C * M)).of_norm_bounded
  intro k
  simp only [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-t * ev k) * ‖a k‖ * ‖u k‖ ≤
      Real.exp (-t * ev k) * M * (C * (|ev k| + 1)) := by gcongr; exact ha k; exact hu k
    _ = _ := by ring

end Series

end SFLean.Full.Operators.Fix.Reuse.OPW042
