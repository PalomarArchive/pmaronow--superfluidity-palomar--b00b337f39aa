module

public import SFLean.Full.Torus.Parameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
open Filter Set
open scoped Topology

namespace SFLean.Full.W.LTX049
open SFLean.Full.Torus SFLean.Full.Defs.Paths

lemma mesh_time_bounds {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hrt : r^2 ≤ t) :
    r^2/2 ≤ t/(⌈t/r^2⌉₊ : ℝ) ∧ t/(⌈t/r^2⌉₊ : ℝ) ≤ r^2 := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hx : 0 < t/r^2 := div_pos ht hr2
  have hn : (0 : ℝ) < ⌈t/r^2⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr hx
  have hx1 : 1 ≤ t/r^2 := (le_div_iff₀ hr2).2 (by simpa using hrt)
  have hu : (⌈t/r^2⌉₊ : ℝ) ≤ 2*(t/r^2) := by
    have := Nat.ceil_lt_add_one hx.le
    linarith
  constructor
  · apply (le_div_iff₀ hn).2
    calc
      r^2/2 * (⌈t/r^2⌉₊ : ℝ) ≤ r^2/2 * (2*(t/r^2)) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = t := by field_simp
  · apply (div_le_iff₀ hn).2
    have := (div_le_iff₀ hr2).mp (Nat.le_ceil (t/r^2))
    nlinarith

lemma eventually_power_small (C e δ : ℝ) (he : 0 < e) (hδ : 0 < δ) :
    ∀ᶠ d : ℝ in atTop, C*d^(-e) < δ := by
  have hz : Tendsto (fun d : ℝ => C*d^(-e)) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop he).const_mul C
  exact hz.eventually_lt_const hδ

theorem LocalScaleThresholdStatement_holds : SFLean.Full.Torus.LocalScaleThresholdStatement := by
  intro sc hsc t ht
  let A : ℝ := 2*sc.α0
  have hA : 0 < A := by dsimp [A]; linarith [hsc.1]
  have hb : 0 < sc.b0 := hsc.2.2.2.2.1.1
  have e1 := eventually_power_small A 1 (t.val/60) (by norm_num)
    (div_pos t.property (by norm_num))
  have e2 := eventually_power_small (A^2) 1 (1/2) (by norm_num) (by norm_num)
  have e3 := eventually_power_small 1 1 (t.val/4) (by norm_num)
    (div_pos t.property (by norm_num))
  have e4 := eventually_power_small A (11/12) 1 (by norm_num) (by norm_num)
  have e5 := eventually_power_small A (2/3) (3*sc.b0/4) (by norm_num) (by positivity)
  have e6 := eventually_power_small sc.b0 (1/3) (1/2) (by norm_num) (by norm_num)
  obtain ⟨D0, hD0⟩ := eventually_atTop.1
    ((eventually_gt_atTop (2 : ℝ)).and (e1.and (e2.and (e3.and (e4.and (e5.and e6))))))
  refine ⟨max 3 D0, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro p hsc' ht' hden hα
  rcases hD0 (D p) ((le_max_right _ _).trans hden) with
    ⟨hd, hsmall, hsquare, hinv, hprod, hsep, hs0⟩
  have hdpos : 0 < D p := by linarith
  have hαpos : 0 < p.α := by linarith [hsc.1, hα.1]
  have hr : 0 < r p := div_pos hαpos hdpos
  have hrA : r p ≤ A / D p := div_le_div_of_nonneg_right hα.2 hdpos.le
  have hrsmall : r p < t.val/60 := by
    apply hrA.trans_lt
    simpa only [Real.rpow_neg_one, div_eq_mul_inv] using hsmall
  have hr1 : r p ≤ 1 := by linarith
  have hrt : r p ^ 2 ≤ t.val := by nlinarith
  have hmesh := mesh_time_bounds hr t.property hrt
  have hτ : p.t.val/(SFLean.Full.Torus.mt p : ℝ) ≤ r p ^ 2 := by
    simpa [SFLean.Full.Torus.mt, ht'] using hmesh.2
  have hr2 : r p ^ 2 ≤ (D p)⁻¹/2 := by
    calc
      r p ^ 2 ≤ (A/D p)^2 := (sq_le_sq₀ hr.le (by positivity)).2 hrA
      _ = (A^2/D p)*(D p)⁻¹ := by field_simp
      _ ≤ (1/2)*(D p)⁻¹ := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_neg_one, div_eq_mul_inv] using hsquare.le)
        (inv_nonneg.mpr hdpos.le)
      _ = (D p)⁻¹/2 := by ring
  change r p ^ 2/2 ≤ p.t.val/(SFLean.Full.Torus.mt p : ℝ) ∧
    p.t.val/(SFLean.Full.Torus.mt p : ℝ) ≤ (D p)⁻¹/2 ∧ (D p)⁻¹ < p.t.val/4 ∧
    r p * D p ^ (1/12 : ℝ) < 1 ∧
    60*(p.t.val/(SFLean.Full.Torus.mt p : ℝ))/p.t.val ≤ r p ∧
    r p < 3*s0 p/4 ∧ s0 p < 1/2
  refine ⟨by simpa [SFLean.Full.Torus.mt, ht'] using hmesh.1,
    hτ.trans hr2, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul, Real.rpow_neg_one, ht'] using hinv
  · calc
      r p * D p ^ (1/12 : ℝ) ≤ (A/D p)*D p ^ (1/12 : ℝ) :=
        mul_le_mul_of_nonneg_right hrA (Real.rpow_nonneg hdpos.le _)
      _ = A*D p ^ (-(11/12 : ℝ)) := by
        rw [show (-(11/12 : ℝ)) = 1/12-1 by norm_num,
          Real.rpow_sub_one hdpos.ne']
        ring
      _ < 1 := hprod
  · apply (div_le_iff₀ p.t.property).2
    calc
      60*(p.t.val/(SFLean.Full.Torus.mt p : ℝ)) ≤ 60*(r p ^ 2) := by linarith
      _ ≤ r p * p.t.val := by rw [ht']; nlinarith
  · calc
      r p = (p.α*D p ^ (-(2/3 : ℝ)))*D p ^ (-(1/3 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hdpos]
        norm_num [r, div_eq_mul_inv, Real.rpow_neg_one]
      _ ≤ (A*D p ^ (-(2/3 : ℝ)))*D p ^ (-(1/3 : ℝ)) := by
        gcongr
        exact hα.2
      _ < (3*sc.b0/4)*D p ^ (-(1/3 : ℝ)) :=
        mul_lt_mul_of_pos_right hsep (Real.rpow_pos_of_pos hdpos _)
      _ = 3*s0 p/4 := by rw [s0, hsc']; ring
  · simpa only [s0, hsc'] using hs0

end SFLean.Full.W.LTX049
