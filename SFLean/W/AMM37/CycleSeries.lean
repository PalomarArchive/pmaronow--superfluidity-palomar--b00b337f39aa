module

public import SFLean.W.AMM.Easy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal

namespace SFLean.Full.W.AMM37

open SFLean.Full.Contrib
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab

theorem exponential_series_bound {f : ℕ → ℝ} {B x : ℝ}
    (hB : 0 ≤ B) (hx : 1 ≤ x) (hf : ∀ m, 0 ≤ f m)
    (hbound : ∀ m : ℕ, f m ≤ B * Real.exp (-((m : ℝ) + 1) * x)) :
    Summable f ∧ (∑' m, f m) ≤ B * (1 - Real.exp (-1))⁻¹ * Real.exp (-x) := by
  have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdom (m : ℕ) : f m ≤ (B * Real.exp (-x)) * Real.exp (-1) ^ m := by
    refine (hbound m).trans ?_
    calc
      B * Real.exp (-((m : ℝ) + 1) * x) ≤
          B * (Real.exp (-x) * Real.exp (-1) ^ m) := by
        apply mul_le_mul_of_nonneg_left _ hB
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [mul_nonneg hm (sub_nonneg.mpr hx)]
      _ = (B * Real.exp (-x)) * Real.exp (-1) ^ m := by ring
  have hs := (summable_geometric_of_lt_one hr0 hr1).mul_left (B * Real.exp (-x))
  have hsf : Summable f := hs.of_nonneg_of_le hf hdom
  refine ⟨hsf, (hsf.tsum_le_tsum hdom hs).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  ring

theorem inverse_time_power_bound {T : ℝ} (hT : 0 < T) (m : ℕ) :
    (((m : ℝ) + 1) * T⁻¹) ^ (-3 / 2 : ℝ) ≤ T ^ (3 / 2 : ℝ) := by
  have hb : 0 < T⁻¹ := inv_pos.mpr hT
  have htime : T⁻¹ ≤ ((m : ℝ) + 1) * T⁻¹ := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hb.le]
  refine (Real.rpow_le_rpow_of_nonpos hb htime (by norm_num)).trans_eq ?_
  rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
    Real.rpow_neg_eq_inv_rpow, inv_inv]

theorem CycleSeriesBoundStatement_holds :
    SFLean.Full.Contrib.AMM.CycleSeriesBoundStatement := by
  intro hheat
  obtain ⟨Ch, hCh, hheat⟩ := hheat
  have hr : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hd : 0 < (1 - Real.exp (-1))⁻¹ := inv_pos.mpr (sub_pos.mpr hr)
  refine ⟨Ch * (1 - Real.exp (-1))⁻¹, mul_pos hCh hd, ?_⟩
  intro C hC a ha n hgap
  let q := SUPT.native a.q
  let H := heatCorrection q.geometry + a.q.T.val ^ (3 / 2 : ℝ)
  have hT : 0 < q.T := a.q.T.property
  have hb : 0 < beta q := inv_pos.mpr hT
  have hhc : 0 ≤ heatCorrection q.geometry := by
    change 0 ≤ ((SUPT.length a.q).val ^ 3)⁻¹
    exact inv_nonneg.mpr (pow_pos (SUPT.length a.q).property 3).le
  have hH : 0 ≤ H := add_nonneg hhc (Real.rpow_nonneg a.q.T.property.le _)
  have hB : 0 ≤ Ch * a.A.card * ((n : ℝ) + 1) ^ 3 * H := by positivity
  obtain ⟨_, hq, _, _, _, hA, hlat, _, _⟩ := ha.2.2
  have htrace (m : ℕ) :
      (auxiliaryTrace q (sites a.q a.A) n (((m : ℝ) + 1) * beta q)).toReal ≤
        Ch * a.A.card * ((n : ℝ) + 1) ^ 3 * H := by
    have hu : 0 < ((m : ℝ) + 1) * beta q := mul_pos (by positivity) hb
    have hh := hheat a.q hq (sites a.q a.A) n (((m : ℝ) + 1) * beta q) hA hlat hu
    have hhreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_ofReal (by positivity), SFLean.Full.W.AMM.sites_card] at hhreal
    refine hhreal.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add le_rfl (inverse_time_power_bound hT m)
  have hnonneg (m : ℕ) : 0 ≤ cycleTerm a.k q (sites a.q a.A) n m := by
    unfold cycleTerm
    positivity
  have hterm (m : ℕ) : cycleTerm a.k q (sites a.q a.A) n m ≤
      (Ch * a.A.card * ((n : ℝ) + 1) ^ 3 * H) *
        Real.exp (-((m : ℝ) + 1) * (beta q * gap a.k q n / 2)) := by
    have hm : 1 ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have he : 0 ≤ Real.exp (-((m : ℝ) + 1) * beta q * gap a.k q n / 2) :=
      (Real.exp_pos _).le
    calc
      cycleTerm a.k q (sites a.q a.A) n m ≤
          Real.exp (-((m : ℝ) + 1) * beta q * gap a.k q n / 2) *
            (auxiliaryTrace q (sites a.q a.A) n (((m : ℝ) + 1) * beta q)).toReal := by
        unfold cycleTerm
        exact mul_le_mul_of_nonneg_right (div_le_self he hm) ENNReal.toReal_nonneg
      _ ≤ Real.exp (-((m : ℝ) + 1) * beta q * gap a.k q n / 2) *
          (Ch * a.A.card * ((n : ℝ) + 1) ^ 3 * H) :=
        mul_le_mul_of_nonneg_left (htrace m) he
      _ = _ := by
        rw [mul_comm (Real.exp _)]
        congr 2
        ring
  obtain ⟨hs, hsum⟩ := exponential_series_bound hB hgap hnonneg hterm
  refine ⟨hs, hsum.trans ?_⟩
  have hexp : -(beta q * gap a.k q n / 2) =
      -(a.k.m0 + n) / (2 * delta q * a.q.T.val) := by
    dsimp [beta, gap, q, SUPT.native]
    ring
  rw [hexp]
  calc
    (Ch * a.A.card * ((n : ℝ) + 1) ^ 3 * H) * (1 - Real.exp (-1))⁻¹ *
        Real.exp (-(a.k.m0 + n) / (2 * delta q * a.q.T.val)) =
      (Ch * (1 - Real.exp (-1))⁻¹) * a.A.card * ((n : ℝ) + 1) ^ 3 * H *
        Real.exp (-(a.k.m0 + n) / (2 * delta q * a.q.T.val)) := by ring
    _ ≤ _ := by gcongr

end SFLean.Full.W.AMM37
