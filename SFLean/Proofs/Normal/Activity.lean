module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
Theorem 1.5 proof (`thm:main-normal`), activity and decay rate.
Source: manuscript edaf382, `03b-normal.tex:181–194`.
The numerical and density nodes remain explicit premises of the frozen contract.
-/

noncomputable section

open Real

namespace SFLean.Normal.Activity

/-- Positive finite-box density when at least one particle is present. -/
theorem rhoL_pos (N : ℕ) (L : ℝ) (hN : 1 ≤ N) (hL : 0 < L) :
    0 < rhoL N L := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  exact div_pos hN0 (pow_pos hL 3)

/-- The cube-root step in the bound for the interaction exponent. -/
theorem packing_root_bound (ε a ρ r : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ha : 0 < a) (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hrho : r ≤ (1 + ε) ^ (1 / 2 : ℝ) * ρ)
    (hg : ρ * a ^ 3 ≤ (ε / 100) ^ 3) :
    (r * a ^ 3) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 6 : ℝ) * (ε / 100) := by
  have hs : (1 + ε) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    gcongr
    linarith
  have hpacking : r * a ^ 3 ≤ Real.sqrt 2 * (ε / 100) ^ 3 := by
    calc r * a ^ 3 ≤ (1 + ε) ^ (1 / 2 : ℝ) * ρ * a ^ 3 := by gcongr
      _ ≤ Real.sqrt 2 * (ρ * a ^ 3) := by nlinarith [mul_pos hρ (pow_pos ha 3)]
      _ ≤ Real.sqrt 2 * (ε / 100) ^ 3 := by gcongr
  calc (r * a ^ 3) ^ (1 / 3 : ℝ)
      ≤ (Real.sqrt 2 * (ε / 100) ^ 3) ^ (1 / 3 : ℝ) := by gcongr
    _ = (2 : ℝ) ^ (1 / 6 : ℝ) * (ε / 100) := by
      rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (ε / 100) 3,
        ← Real.rpow_mul (by positivity)]
      norm_num

/-- The activity upper bound gives the decay-rate lower bound. -/
theorem gamma_lower_bound (ε T z : ℝ) (hε : 0 < ε) (hT : 0 < T) (hz : 0 < z)
    (hbound : z ≤ (1 + ε) ^ (-(1 / 2 : ℝ))) :
    Real.sqrt (T * Real.log (1 + ε)) / 2 ≤
      Real.sqrt (Real.log (1 / z) / (2 * T⁻¹)) := by
  have hbase : 0 < 1 + ε := by positivity
  have hη : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
  have hlog : Real.log z ≤ -(1 / 2 : ℝ) * Real.log (1 + ε) := by
    calc Real.log z ≤ Real.log ((1 + ε) ^ (-(1 / 2 : ℝ))) :=
        Real.log_le_log hz hbound
      _ = _ := Real.log_rpow hbase _
  have hlogInv : Real.log (1 + ε) / 2 ≤ Real.log (1 / z) := by
    rw [one_div, Real.log_inv]
    linarith
  have hrad : T * Real.log (1 + ε) / 4 ≤
      Real.log (1 / z) / (2 * T⁻¹) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * T⁻¹)]
    convert hlogInv using 1 <;> field_simp <;> ring
  calc Real.sqrt (T * Real.log (1 + ε)) / 2
      = Real.sqrt (T * Real.log (1 + ε) / 4) := by
        rw [Real.sqrt_div (by positivity)]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ _ := Real.sqrt_le_sqrt hrad

/-- Conversion of the wavelength prefactor from inverse temperature to temperature. -/
theorem wavelength_scaling (L T : ℝ) (hL : 0 < L) (hT : 0 < T) :
    (L / lam T⁻¹) ^ 3 = (L ^ 2 * T / (4 * Real.pi)) ^ (3 / 2 : ℝ) := by
  have hpi := Real.pi_pos
  have hsq : (L / lam T⁻¹) ^ 2 = L ^ 2 * T / (4 * Real.pi) := by
    rw [div_pow, lam, Real.sq_sqrt (by positivity)]
    field_simp
  rw [← hsq, ← Real.rpow_natCast (L / lam T⁻¹) 2,
    ← Real.rpow_mul (by unfold lam; positivity)]
  norm_num

end SFLean.Normal.Activity

namespace SFLean.Normal

/-- N9b: the full activity, interaction-exponent, decay-rate, and wavelength chain. -/
theorem node_n9b : NodeN9Statement := by
  intro hnum hdensity ε a ρ N L T hε hε1 ha hρ hN hL hg hrho hT
  have hpi := Real.pi_pos
  have hbase : 0 < 1 + ε := by positivity
  have hTpos : 0 < T := lt_of_lt_of_le (by unfold tHi; positivity) hT
  have hβ : 0 < T⁻¹ := inv_pos.mpr hTpos
  have hrpos : 0 < rhoL N L := Activity.rhoL_pos N L hN hL
  have hlampos : 0 < lam T⁻¹ := by unfold lam; positivity
  obtain ⟨_, _, _, hexponentConst, _, hsmall⟩ := hnum
  obtain ⟨hthermalDensity, hexcludedDensity, hidentity⟩ := hdensity
  have hx0 : 0 ≤ epsEx N L a := by unfold epsEx; positivity
  have hx3 : epsEx N L a ≤ 1.6e-4 * ε ^ 3 :=
    hexcludedDensity ε ρ (rhoL N L) a hε hε1 hρ ha hrho hg
  have hcube : ε ^ 3 ≤ ε := by
    have hsquare : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hsquare)]
  have hxε : epsEx N L a ≤ 1.6e-4 * ε := by nlinarith
  have hxconst : epsEx N L a ≤ 1.6e-4 := by nlinarith
  have hxlt : epsEx N L a < 1 := lt_of_le_of_lt hxconst (by norm_num)
  have hdenom : 0 < 1 - epsEx N L a := sub_pos.mpr hxlt
  have hthermal : rhoL N L * lam T⁻¹ ^ 3 ≤ (1 + ε)⁻¹ :=
    hthermalDensity ε ρ (rhoL N L) T hε hρ hrpos.le hrho hT
  have hinvOne : (1 + ε)⁻¹ ≤ 1 := by
    rw [inv_le_iff_one_le_mul₀ hbase]
    linarith
  have hthermalRoot : (rhoL N L * lam T⁻¹ ^ 3) ^ (2 / 3 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (hthermal.trans hinvOne) (by norm_num)
  have hpackingRoot :=
    Activity.packing_root_bound ε a ρ (rhoL N L) hε hε1 ha hρ hrpos.le hrho hg
  have hbeta : T⁻¹ * rhoL N L * a ≤
      (2 : ℝ) ^ (1 / 6 : ℝ) * (ε / 100) / (4 * Real.pi) := by
    rw [hidentity T⁻¹ (rhoL N L) a hβ hrpos ha]
    calc (rhoL N L * lam T⁻¹ ^ 3) ^ (2 / 3 : ℝ) *
          (rhoL N L * a ^ 3) ^ (1 / 3 : ℝ) / (4 * Real.pi)
        ≤ 1 * ((2 : ℝ) ^ (1 / 6 : ℝ) * (ε / 100)) / (4 * Real.pi) := by gcongr
      _ = _ := by ring
  have hexponent :
      152 * Real.pi / 3 * (T⁻¹ * rhoL N L * a / (1 - epsEx N L a)) ≤ 0.143 * ε := by
    calc 152 * Real.pi / 3 * (T⁻¹ * rhoL N L * a / (1 - epsEx N L a))
        ≤ 152 * Real.pi / 3 *
          (((2 : ℝ) ^ (1 / 6 : ℝ) * (ε / 100) / (4 * Real.pi)) / (1 - 1.6e-4)) := by
            gcongr
      _ = ((38 / 3 : ℝ) * (2 : ℝ) ^ (1 / 6 : ℝ) / (1 - 1.6e-4)) * (ε / 100) := by
        field_simp
        <;> ring
      _ ≤ 14.3 * (ε / 100) := mul_le_mul_of_nonneg_right hexponentConst (by positivity)
      _ = 0.143 * ε := by ring
  have hfugpos : 0 < fug N L a T⁻¹ := by unfold fug; positivity
  obtain ⟨hexpsmall, hsqrt, hinv, hproduct⟩ := hsmall ε hε.le hε1
  have hinvBound := hinv (epsEx N L a) hx0 hxε
  have hexpBound : Real.exp
      (152 * Real.pi / 3 * (T⁻¹ * rhoL N L * a / (1 - epsEx N L a))) ≤
      1 + 0.165 * ε := (Real.exp_le_exp.mpr hexponent).trans hexpsmall
  have hsqrtTwo : (1.17 : ℝ) ≤ Real.sqrt 2 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hlinear : 1 + 0.17 * ε ≤ (1 + ε) ^ (1 / 2 : ℝ) := by
    calc 1 + 0.17 * ε ≤ 1 + (Real.sqrt 2 - 1) * ε := by nlinarith
      _ ≤ _ := hsqrt
  have hfugBound : fug N L a T⁻¹ ≤ (1 + ε) ^ (-(1 / 2 : ℝ)) := by
    calc fug N L a T⁻¹
        = (rhoL N L * lam T⁻¹ ^ 3) * (1 - epsEx N L a)⁻¹ *
            Real.exp (152 * Real.pi / 3 * (T⁻¹ * rhoL N L * a / (1 - epsEx N L a))) := by
              rw [fug, div_eq_mul_inv]
      _ ≤ (1 + ε)⁻¹ * (1 + 0.00017 * ε) * (1 + 0.165 * ε) := by gcongr
      _ = (1 + ε)⁻¹ * ((1 + 0.00017 * ε) * (1 + 0.165 * ε)) := by ring
      _ ≤ (1 + ε)⁻¹ * (1 + 0.17 * ε) := by gcongr
      _ ≤ (1 + ε)⁻¹ * (1 + ε) ^ (1 / 2 : ℝ) := by gcongr
      _ = (1 + ε) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hbase]
        norm_num
  have hfuglt : fug N L a T⁻¹ < 1 := hfugBound.trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num))
  exact ⟨hxlt, hexponent, hfugpos, hfugBound, hfuglt,
    Activity.gamma_lower_bound ε T (fug N L a T⁻¹) hε hTpos hfugpos hfugBound,
    Activity.wavelength_scaling L T hL hTpos⟩

end SFLean.Normal
