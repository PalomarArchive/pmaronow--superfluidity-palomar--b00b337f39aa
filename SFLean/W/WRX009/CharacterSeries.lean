module

public import SFLean.W.WRX009.FiniteCharacters

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.WRX009

theorem characterSeries_jets (d : ℕ → ℕ) (p : (k : ℕ) → Fin (d k) → ℝ)
    (c : ℝ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hM : Summable (fun k => w k * ∑ i, (1 + (c * p k i) ^ 2))) :
    ContDiff ℝ 2 (fun s => ∑' k, characterJet (d k) (p k) c (w k) 0 s) ∧
    HasDerivAt (fun s => ∑' k, characterJet (d k) (p k) c (w k) 0 s)
      (∑' k, characterJet (d k) (p k) c (w k) 1 0) 0 ∧
    HasDerivAt (deriv (fun s => ∑' k, characterJet (d k) (p k) c (w k) 0 s))
      (∑' k, characterJet (d k) (p k) c (w k) 2 0) 0 := by
  have hs (j : ℕ) (hj : j ≤ 2) (s : ℝ) :
      Summable (fun k => characterJet (d k) (p k) c (w k) j s) :=
    .of_norm_bounded hM (fun k => characterJet_norm_bound _ _ _ _ (hw k) j hj s)
  have hd (j : ℕ) (hj : j + 1 ≤ 2) (s : ℝ) :
      HasDerivAt (fun x => ∑' k, characterJet (d k) (p k) c (w k) j x)
        (∑' k, characterJet (d k) (p k) c (w k) (j + 1) s) s :=
    hasDerivAt_tsum hM
      (fun k x => characterJet_hasDerivAt _ _ _ _ j x)
      (fun k x => characterJet_norm_bound _ _ _ _ (hw k) (j + 1) hj x)
      (hs j (by omega) 0) s
  have hc : ContDiff ℝ 2 (fun s => ∑' k, characterJet (d k) (p k) c (w k) 0 s) := by
    apply contDiff_tsum (v := fun _ k => w k * ∑ i, (1 + (c * p k i) ^ 2))
      (fun k => characterJet_contDiff _ _ _ _ 0) (fun _ _ => hM)
    intro j k s hj
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, characterJet_iteratedDeriv]
    exact characterJet_norm_bound _ _ _ _ (hw k) j (by exact_mod_cast hj) s
  have heq : deriv (fun s => ∑' k, characterJet (d k) (p k) c (w k) 0 s) =
      (fun s => ∑' k, characterJet (d k) (p k) c (w k) 1 s) := by
    funext s
    exact (hd 0 (by norm_num) s).deriv
  refine ⟨hc, hd 0 (by norm_num) 0, ?_⟩
  rw [heq]
  exact hd 1 (by norm_num) 0

theorem characterMajorant_summable (d : ℕ → ℕ)
    (p : (k : ℕ) → Fin (d k) → ℝ) (c : ℝ) (w : ℕ → ℝ)
    (h0 : Summable (fun k => w k * (d k : ℝ)))
    (h2 : Summable (fun k => w k * ∑ i, (p k i) ^ 2)) :
    Summable (fun k => w k * ∑ i, (1 + (c * p k i) ^ 2)) := by
  convert h0.add (h2.mul_left (c ^ 2)) using 1
  funext k
  simp only [Finset.sum_add_distrib, mul_pow, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

end SFLean.Full.W.WRX009
