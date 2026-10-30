module

public import SFLean.Full.Contrib.CMM.TraceLeaves

@[expose] public section

noncomputable section

open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM37

open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Slab

theorem exponential_series_bound {f : ℕ → ℝ} {B x : ℝ}
    (hB : 0 ≤ B) (hx : 1 ≤ x) (hf : ∀ m, 0 ≤ f m)
    (hbound : ∀ m, f m ≤ B * Real.exp (-((m : ℝ) + 1) * x)) :
    Summable f ∧ (∑' m, f m) ≤
      B * Real.exp (-x) * (1 - Real.exp (-1))⁻¹ := by
  have hr : 0 ≤ Real.exp (-1 : ℝ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hg := (summable_geometric_of_lt_one hr hr1).mul_left (B * Real.exp (-x))
  have hmajor (m : ℕ) : f m ≤ B * Real.exp (-x) * Real.exp (-1) ^ m := by
    calc
      f m ≤ B * Real.exp (-((m : ℝ) + 1) * x) := hbound m
      _ ≤ B * (Real.exp (-x) * Real.exp (-1) ^ m) := by
        apply mul_le_mul_of_nonneg_left _ hB
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      _ = B * Real.exp (-x) * Real.exp (-1) ^ m := by ring
  have hs := hg.of_nonneg_of_le hf hmajor
  refine ⟨hs, (hs.tsum_le_tsum hmajor hg).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1]

theorem cycleTerm_bound (k : KernelConstants) (q : Parameters) (A : Finset Site)
    (n : ℕ) (Ch : ℝ) (hCh : 0 ≤ Ch) (hT : 0 < q.T)
    (hcorr : 0 ≤ heatCorrection q.geometry)
    (hheat : ∀ u, 0 < u → auxiliaryTrace q A n u ≤ ENNReal.ofReal
      (Ch * A.card * ((n : ℝ) + 1)^3 *
        (heatCorrection q.geometry + u^(-3/2 : ℝ)))) (m : ℕ) :
    0 ≤ cycleTerm k q A n m ∧
    cycleTerm k q A n m ≤
      (Ch * A.card * ((n : ℝ) + 1)^3 *
        (heatCorrection q.geometry + q.T^(3/2 : ℝ))) *
          Real.exp (-((m : ℝ) + 1) * (beta q * gap k q n / 2)) := by
  have hb : 0 < beta q := inv_pos.mpr hT
  have hm : 1 ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmp : 0 < (m : ℝ) + 1 := by positivity
  have hu : 0 < ((m : ℝ) + 1) * beta q := mul_pos hmp hb
  have hbu : beta q ≤ ((m : ℝ) + 1) * beta q := by nlinarith
  have hpow : (((m : ℝ) + 1) * beta q)^(-3/2 : ℝ) ≤ q.T^(3/2 : ℝ) := by
    calc
      (((m : ℝ) + 1) * beta q)^(-3/2 : ℝ) ≤ (beta q)^(-3/2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hb hbu (by norm_num)
      _ = q.T^(3/2 : ℝ) := by
        rw [show (-3/2 : ℝ) = -(3/2 : ℝ) by ring,
          Real.rpow_neg_eq_inv_rpow]
        simp [beta]
  have hpre : 0 ≤ Ch * A.card * ((n : ℝ) + 1)^3 := by positivity
  have htrace : (auxiliaryTrace q A n (((m : ℝ) + 1) * beta q)).toReal ≤
      Ch * A.card * ((n : ℝ) + 1)^3 *
        (heatCorrection q.geometry + q.T^(3/2 : ℝ)) := by
    calc
      _ ≤ Ch * A.card * ((n : ℝ) + 1)^3 *
          (heatCorrection q.geometry + (((m : ℝ) + 1) * beta q)^(-3/2 : ℝ)) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hheat _ hu)
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) hpre
  constructor
  · unfold cycleTerm SFLean.Full.Contrib.AMM.cycleTerm
    positivity
  · unfold cycleTerm SFLean.Full.Contrib.AMM.cycleTerm
    calc
      _ ≤ Real.exp (-((m : ℝ) + 1) * beta q * gap k q n / 2) *
          (auxiliaryTrace q A n (((m : ℝ) + 1) * beta q)).toReal := by
        apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
        exact div_le_self (Real.exp_nonneg _) hm
      _ ≤ Real.exp (-((m : ℝ) + 1) * beta q * gap k q n / 2) *
          (Ch * A.card * ((n : ℝ) + 1)^3 *
            (heatCorrection q.geometry + q.T^(3/2 : ℝ))) :=
        mul_le_mul_of_nonneg_left htrace (Real.exp_nonneg _)
      _ = _ := by
        rw [mul_comm]
        congr 2
        ring

theorem CycleSeriesBoundStatement_holds :
    SFLean.Full.Contrib.CMM.CycleSeriesBoundStatement := by
  intro hheat
  obtain ⟨Ch, hCh, hheat⟩ := hheat
  have hgeo : 0 < (1 - Real.exp (-1 : ℝ))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  refine ⟨Ch * (1 - Real.exp (-1))⁻¹, mul_pos hCh hgeo, ?_⟩
  intro C hC a ha n hx
  have hq : basicRanges a.q := ha.2.1
  have hT : 0 < a.q.T := hq.2.2.2.2.2.1
  have hdelta : 0 < delta a.q := by
    unfold delta
    linarith [hq.2.2.2.2.2.2.1]
  have hcorr : 0 ≤ heatCorrection a.q.geometry := by
    cases he : a.q.geometry with
    | torus L =>
      rw [heatCorrection]
      apply inv_nonneg.mpr
      simpa only [he] using hq.2.2.1.le
    | container U => exact le_rfl
  have hterms := cycleTerm_bound a.constants a.q a.sites n Ch hCh.le hT hcorr
    (fun u hu => hheat a.q hq a.sites n u ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 hu)
  have hB : 0 ≤ Ch * a.sites.card * ((n : ℝ) + 1)^3 *
      (heatCorrection a.q.geometry + a.q.T^(3/2 : ℝ)) := by positivity
  obtain ⟨hs, hsum⟩ := exponential_series_bound hB hx
    (fun m => (hterms m).1) (fun m => (hterms m).2)
  refine ⟨hs, hsum.trans ?_⟩
  have hexponent : -(beta a.q * gap a.constants a.q n / 2) =
      -(a.constants.m0 + n) / (2 * delta a.q * a.q.T) := by
    unfold beta gap
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hexponent]
  calc
    _ = (Ch * (1 - Real.exp (-1))⁻¹) * a.sites.card * ((n : ℝ) + 1)^3 *
        (heatCorrection a.q.geometry + a.q.T^(3/2 : ℝ)) *
          Real.exp (-(a.constants.m0 + n) / (2 * delta a.q * a.q.T)) := by ring
    _ ≤ _ := by gcongr

end SFLean.Full.W.CMM37
