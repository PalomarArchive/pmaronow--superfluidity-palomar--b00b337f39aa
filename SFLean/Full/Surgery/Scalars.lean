module

public import SFLean.Full.Surgery.GlobalNodes
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Positive denominators and exact diagonal/off-diagonal counting. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.Surgery
open SFLean.SkeletonB

theorem correctedNumerics (S : SurgeryModel) : CorrectedNumericsStatement S := by
  intro r K p px lam εmax crec hch hinput
  rcases hinput with ⟨hm,han,h4,h4p,h5,hgood,hcon,hn⟩
  rcases h5 with ⟨hG,hC,henv,hprob,hk,hp0,hpenv,hR,hRc,hRoute,hList,
    hbad,hvuln,h5a,h5c,h5d⟩
  rcases hn with ⟨hK,hK0,hp,hpx,hlam,hM,hε,hεk,hrec,hpmin,hpxenv,heps,hη⟩
  have hlog : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hc : 0 < crec := lt_of_lt_of_le (by nlinarith [mul_nonneg hch hε.le]) hrec
  have he0 : 0 < SFLean.Surgery.epsilon0 εmax crec := lt_min hε hc
  have hden : 0 < 1-Real.exp (-2*SFLean.Surgery.epsilon0 εmax crec) := by
    have hex : Real.exp (-2*SFLean.Surgery.epsilon0 εmax crec) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hmax : 0 < max (1 : ℝ) r.Cch := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hθ : 0 < SFLean.Surgery.thetaCross r.κ r.Cch :=
    lt_min (by linarith) (one_div_pos.mpr hmax)
  have hθone : SFLean.Surgery.thetaCross r.κ r.Cch ≤ 1 := by
    apply (min_le_right _ _).trans
    exact (one_div_le_one_div_of_le zero_lt_one (le_max_left _ _)).trans (by norm_num)
  exact ⟨hc,he0,hden,⟨hθ,hθone⟩,mul_nonneg hθ.le hch⟩

theorem groupCounting : GroupCountingStatement := by
  intro m K A B t hm hK hdiag hoff
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hcard : (Finset.Icc 1 m).card = m := by simp
  have hrow : ∀ a ∈ Finset.Icc 1 m,
      (∑ b ∈ Finset.Icc 1 m, t a b) ≤
        (m : ℝ) * (B/K) + (A/K-B/K) := by
    intro a ha
    calc
      _ ≤ ∑ b ∈ Finset.Icc 1 m, (B/K + if b = a then A/K-B/K else 0) := by
        apply Finset.sum_le_sum
        intro b hb
        by_cases he : b = a
        · subst b
          simpa using hdiag a ha
        · simpa [he] using hoff a ha b hb (Ne.symm he)
      _ = _ := by simp [Finset.sum_add_distrib,ha,hcard]
  have hsum : (∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m, t a b) ≤
      (m : ℝ) * ((m : ℝ)*(B/K)+(A/K-B/K)) := by
    calc
      _ ≤ ∑ a ∈ Finset.Icc 1 m, ((m : ℝ)*(B/K)+(A/K-B/K)) :=
        Finset.sum_le_sum hrow
      _ = _ := by simp [hcard]; ring
  calc
    _ ≤ (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ((m : ℝ)*(B/K)+(A/K-B/K))) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by field_simp; ring

end SFLean.Full.Surgery
