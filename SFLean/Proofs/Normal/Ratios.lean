module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Canonical insertion ratios and nonempty domains

Source: Aronow–Lopatto, manuscript `edaf382`, Chapter 4, Lemma 4.1
(`lem:normal-ratio`) and the domain induction in the proof of Theorem 1.5.
The insertion estimate and deletion of particles are explicit hypotheses.
-/

noncomputable section

namespace SFLean.Normal
namespace Ratios

/-- The insertion excluded fraction is bounded by the final excluded fraction. -/
theorem epsJ_le_epsEx {j N : ℕ} {L a : ℝ} (hjN : j ≤ N)
    (hL : 0 < L) (ha : 0 < a) : epsJ j L a ≤ epsEx N L a := by
  have hjN' : (j : ℝ) - 1 ≤ (N : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hjN
    linarith
  calc
    epsJ j L a ≤ 36 * Real.pi * (N : ℝ) * a ^ 3 / L ^ 3 := by
      unfold epsJ
      gcongr
    _ = epsEx N L a := by unfold epsEx rhoL; ring

/-- Each insertion factor at an index up to N is at most the final activity. -/
theorem insertion_factor_le_fug {j N : ℕ} {L a β : ℝ}
    (hjN : j ≤ N) (hL : 0 < L) (ha : 0 < a)
    (hβ : 0 < β) (hε : epsEx N L a < 1) :
    j * lam β ^ 3 / (L ^ 3 * (1 - epsJ j L a)) *
      Real.exp (152 * Real.pi / 3 *
        (β * ((j : ℝ) - 1) * a / ((1 - epsJ j L a) * L ^ 3))) ≤
      fug N L a β := by
  have hεj := epsJ_le_epsEx hjN hL ha
  have hdN : 0 < 1 - epsEx N L a := sub_pos.mpr hε
  have hden : 1 - epsEx N L a ≤ 1 - epsJ j L a := by linarith
  have hjN' : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hjN
  have hlam : 0 ≤ lam β ^ 3 := by unfold lam; positivity
  have hrho : 0 ≤ rhoL N L := by unfold rhoL; positivity
  have hpref : (j : ℝ) * lam β ^ 3 / (L ^ 3 * (1 - epsJ j L a)) ≤
      rhoL N L * lam β ^ 3 / (1 - epsEx N L a) := by
    calc
      _ = ((j : ℝ) / L ^ 3 * lam β ^ 3) / (1 - epsJ j L a) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ ((N : ℝ) / L ^ 3 * lam β ^ 3) / (1 - epsEx N L a) := by
        apply div_le_div₀ (by positivity) _ hdN hden
        exact mul_le_mul_of_nonneg_right
          ((div_le_div_iff_of_pos_right (pow_pos hL 3)).mpr hjN') hlam
      _ = _ := rfl
  have hexp : β * ((j : ℝ) - 1) * a / ((1 - epsJ j L a) * L ^ 3) ≤
      β * rhoL N L * a / (1 - epsEx N L a) := by
    calc
      _ = (β * (((j : ℝ) - 1) / L ^ 3) * a) / (1 - epsJ j L a) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ (β * ((N : ℝ) / L ^ 3) * a) / (1 - epsEx N L a) := by
        apply div_le_div₀ (by positivity) _ hdN hden
        apply mul_le_mul_of_nonneg_right _ ha.le
        apply mul_le_mul_of_nonneg_left _ hβ.le
        apply (div_le_div_iff_of_pos_right (pow_pos hL 3)).mpr
        linarith
      _ = _ := rfl
  unfold fug
  apply mul_le_mul hpref _ (Real.exp_pos _).le (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- The final activity is nonnegative throughout the dilute parameter range. -/
theorem fug_nonneg {N : ℕ} {L a β : ℝ} (hL : 0 < L)
    (hε : epsEx N L a < 1) : 0 ≤ fug N L a β := by
  have hd : 0 < 1 - epsEx N L a := sub_pos.mpr hε
  unfold fug rhoL lam
  positivity

/-- Lemma 4.1's telescoping consequence, with the frozen hypotheses. -/
theorem ratio_consequence (G : TorusGas) (hB : BasicStatement G)
    (hD : DomainMonoStatement G) (hI : Lemma41Statement G) :
    LemNormalRatioConsequenceStatement G := by
  intro N L a β hstd hε m
  rcases hstd with ⟨hN, hL, ha, hβ, hadm⟩
  have hfug : 0 ≤ fug N L a β := fug_nonneg hL hε
  induction m with
  | zero => intro _; simp
  | succ m ih =>
      intro hm
      have hmN : m ≤ N := by omega
      have hj : 1 ≤ N - m := by omega
      have hjN : N - m ≤ N := Nat.sub_le N m
      have hadmj := hD N (N - m) L a hjN hadm
      have hadmp := hD N (N - m - 1) L a (by omega) hadm
      have hεj : epsJ (N - m) L a < 1 :=
        (epsJ_le_epsEx hjN hL ha).trans_lt hε
      have hstep := (hI (N - m) L a β hj hL ha hβ hadmp hεj).2
      have hZ : 0 ≤ G.Z (N - m) L a β :=
        (hB.1 (N - m) L a β ⟨hj, hL, ha, hβ, hadmj⟩).1.le
      have hindex : N - (m + 1) = N - m - 1 := by omega
      calc
        G.Z (N - (m + 1)) L a β = G.Z (N - m - 1) L a β := by rw [hindex]
        _ ≤ fug N L a β * G.Z (N - m) L a β :=
          hstep.trans (mul_le_mul_of_nonneg_right
            (insertion_factor_le_fug hjN hL ha hβ hε) hZ)
        _ ≤ fug N L a β * (fug N L a β ^ m * G.Z N L a β) :=
          mul_le_mul_of_nonneg_left (ih hmN) hfug
        _ = fug N L a β ^ (m + 1) * G.Z N L a β := by ring

/-- Theorem 1.5's domain induction begins at zero particles. -/
theorem normal_domain (G : TorusGas) (hB : BasicStatement G)
    (hI : Lemma41Statement G) : NormalDomainStatement G := by
  intro N L a β hL ha hβ hε
  have hβr : 0 < (β : ℝ) := Nat.cast_pos.mpr hβ
  have hall : ∀ j : ℕ, j ≤ N → G.adm j L a := by
    intro j
    induction j with
    | zero => intro _; exact (hB.2 L a (β : ℝ) hL ha hβr).1
    | succ j ih =>
        intro hjN
        have hadm : G.adm (j + 1 - 1) L a := by
          simpa using ih (by omega)
        exact (hI (j + 1) L a (β : ℝ) (by omega) hL ha hβr hadm
          ((epsJ_le_epsEx hjN hL ha).trans_lt hε)).1
  exact hall N le_rfl

end Ratios

/-- Node N5: the canonical ratio consequence and the domain induction. -/
theorem node_n5 (G : TorusGas) : NodeN5Statement G := by
  intro hB hD hI
  exact ⟨Ratios.ratio_consequence G hB hD hI, Ratios.normal_domain G hB hI⟩

end SFLean.Normal
