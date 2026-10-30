module

public import SFLean.Full.Contrib.AFC.Tests
public import SFLean.W.AFC.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.W.AFC10
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC
open SFLean.Full.W.AFC

theorem interval_gaussian_tail (hi : IntervalDiameterLawStatement)
    {C c : ℝ}
    (hg : ∀ u r y, 0 < u → 0 < r →
      motion u y {z | r < pathDiameter z} ≤
        ENNReal.ofReal (C*Real.exp (-c*r^2/u)))
    {u r a b : ℝ} (hu : 0 < u) (hr : 0 < r)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (y : R3) :
    motion u y {z | r < diameterOn a b z} ≤
      ENNReal.ofReal (C*Real.exp (-c*r^2/(u*(b-a)))) := by
  calc
    _ = ((motion u y).map (diameterOn a b)) (Ioi r) := by
      rw [Measure.map_apply (diameterOn_continuous a b).measurable measurableSet_Ioi]
      rfl
    _ = ((motion (u*(b-a)) 0).map pathDiameter) (Ioi r) := by
      rw [hi u hu y a b ha hab hb]
    _ = motion (u*(b-a)) 0 {z | r < pathDiameter z} := by
      rw [Measure.map_apply pathDiameter_continuous.measurable measurableSet_Ioi]
      rfl
    _ ≤ _ := hg _ _ _ (mul_pos hu (sub_pos.mpr hab)) hr

theorem window_exponent {D b c : ℝ} (hD : 0 < D) :
    -c*(b*D^(-(1/3) : ℝ)/16)^2/D⁻¹ =
      -(c*b^2/256)*D^(1/3 : ℝ) := by
  have hp : (D^(-(1/3) : ℝ))^2*D = D^(1/3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le,
      ← Real.rpow_add_one hD.ne']
    norm_num
  rw [div_inv_eq_mul, div_pow, mul_pow]
  calc
    _ = -(c*b^2/256)*((D^(-(1/3) : ℝ))^2*D) := by ring
    _ = _ := by rw [hp]

theorem window_exp_polynomial_floor {k : ℝ} (hk : 0 < k) (a : ℝ) :
    ∃ D0 : ℝ, 2 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
      Real.exp (-k*D^(1/3 : ℝ)) ≤ D^(-a) := by
  have hl : Tendsto (fun D : ℝ => D^a*Real.exp (-k*D^(1/3 : ℝ)))
      atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (3*a) k hk).comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3))
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with D hD
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul hD]
    congr 2
    ring
  obtain ⟨D1, hD1⟩ := eventually_atTop.1 ((tendsto_order.1 hl).2 1 (by norm_num))
  refine ⟨max 3 D1, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro D hDen
  have hD3 : 3 ≤ D := (le_max_left _ _).trans hDen
  have hD : 0 < D := by linarith
  rw [Real.rpow_neg hD.le, ← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hD a)).mpr
  nlinarith [hD1 D ((le_max_right _ _).trans hDen)]

theorem MarginWindowsStatement_holds :
    SFLean.Full.Contrib.AFC.MarginWindowsStatement := by
  intro hi hg s hs t a ht _ha
  obtain ⟨C, c, hC, hc, hG⟩ := hg
  have hb : 0 < s.b := hs.2.2.2.2.1
  obtain ⟨D0, hD0, hpoly⟩ := window_exp_polynomial_floor
    (show 0 < c*s.b^2/256 by positivity) a
  refine ⟨2*C, D0, by positivity, hD0, ?_⟩
  intro q hqt _hAlpha hDen hscale y
  have hD : 0 < density q := lt_trans (by norm_num : (0:ℝ) < 2) (hD0.trans_le hDen)
  have hdelta : 0 < delta q := by simp only [delta, hqt]; positivity
  have hw : 0 < (density q)⁻¹/delta q := div_pos (inv_pos.mpr hD) hdelta
  have hwHalf : (density q)⁻¹/delta q < 1/2 := by
    apply (div_lt_iff₀ hdelta).mpr
    dsimp only [delta]
    linarith [hscale.1]
  have hthreshold : 0 < closeScale s q/16 := by
    unfold closeScale
    positivity
  have htime : delta q*((density q)⁻¹/delta q) = (density q)⁻¹ := by
    field_simp
  have hfirst := interval_gaussian_tail hi hG hdelta hthreshold
    (a := 0) (b := (density q)⁻¹/delta q) le_rfl hw
    (by linarith) y
  have hlast := interval_gaussian_tail hi hG hdelta hthreshold
    (a := 1-(density q)⁻¹/delta q) (b := 1)
    (by linarith) (by linarith) le_rfl y
  rw [sub_zero, htime] at hfirst
  rw [show 1-(1-(density q)⁻¹/delta q) = (density q)⁻¹/delta q by ring,
    htime] at hlast
  have hexp : -c*(closeScale s q/16)^2/(density q)⁻¹ =
      -(c*s.b^2/256)*density q^(1/3 : ℝ) := by
    exact window_exponent hD
  rw [hexp] at hfirst hlast
  have hcover : {z | marginBad s q 2 z} ⊆
      {z | closeScale s q/16 < diameterOn 0 ((density q)⁻¹/delta q) z} ∪
      {z | closeScale s q/16 < diameterOn (1-(density q)⁻¹/delta q) 1 z} := by
    intro z hz
    change ¬(_ ≤ _ ∧ _ ≤ _) at hz
    by_cases hf : diameterOn 0 ((density q)⁻¹/delta q) z ≤ closeScale s q/16
    · exact Or.inr (lt_of_not_ge (fun hl => hz ⟨hf, hl⟩))
    · exact Or.inl (lt_of_not_ge hf)
  calc
    _ ≤ _ := measure_mono hcover
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C*Real.exp (-(c*s.b^2/256)*density q^(1/3 : ℝ))) +
        ENNReal.ofReal (C*Real.exp (-(c*s.b^2/256)*density q^(1/3 : ℝ))) :=
      add_le_add hfirst hlast
    _ = ENNReal.ofReal (2*C*Real.exp (-(c*s.b^2/256)*density q^(1/3 : ℝ))) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (2*C*density q^(-a)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpoly _ hDen) (by positivity))

end SFLean.Full.W.AFC10
