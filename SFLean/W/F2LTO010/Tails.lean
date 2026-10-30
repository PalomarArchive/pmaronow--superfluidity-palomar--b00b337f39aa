module

public import OAI.Analysis.HardSphere.Bridges.PhysicalTrialTail
public import OAI.Analysis.HardSphere.Bridges.WienerGaussian

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2LTO010
open OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
  OAI.HardSphere.GaussianPacking

theorem scalarBridge_gaussian_tail :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R : ℝ, 0 ≤ R →
      bridgeLaw {β | R ≤ ‖β‖} ≤ ENNReal.ofReal (C*Real.exp (-c*R^2)) := by
  obtain ⟨c,hc,hi⟩ := ProbabilityTheory.IsGaussian.exists_integrable_exp_sq bridgeLaw
  let J : ℝ := ∫ β, Real.exp (c*‖β‖^2) ∂bridgeLaw
  refine ⟨max 1 J,c,lt_of_lt_of_le zero_lt_one (le_max_left _ _),hc,?_⟩
  intro R hR
  have hsub : {β : C(Time,ℝ) | R ≤ ‖β‖} ⊆
      {β | ENNReal.ofReal (Real.exp (c*R^2)) ≤ ENNReal.ofReal (Real.exp (c*‖β‖^2))} := by
    intro β hβ
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hβ 2) hc.le))
  apply (measure_mono hsub).trans
  have hm : Measurable (fun β : C(Time,ℝ) => ENNReal.ofReal (Real.exp (c*‖β‖^2))) := by
    fun_prop
  apply (meas_ge_le_lintegral_div (μ := bridgeLaw) hm.aemeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos (c*R^2)))) ENNReal.ofReal_ne_top).trans
  rw [←ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (fun _ => (Real.exp_pos _).le)), div_eq_mul_inv,
    ←ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ←Real.exp_neg,
    ←ENNReal.ofReal_mul (integral_nonneg (fun _ => (Real.exp_pos _).le))]
  apply ENNReal.ofReal_le_ofReal
  change J*Real.exp (-(c*R^2)) ≤ max 1 J*Real.exp (-c*R^2)
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem bridgeNoise_gaussian_tail :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R : ℝ, 0 ≤ R →
      Bridge.law {β | R ≤ ‖β‖} ≤ ENNReal.ofReal (C*Real.exp (-c*R^2)) := by
  obtain ⟨C,c,hC,hc,hbound⟩ := scalarBridge_gaussian_tail
  refine ⟨3*C,c,by positivity,hc,?_⟩
  intro R hR
  have hsub : {β : Bridge.Noise | R ≤ ‖β‖} ⊆ ⋃ j : Fin 3, {β | R ≤ ‖β j‖} := by
    intro β hβ
    change R ≤ ‖β‖ at hβ
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖β j‖)
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty)
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    change R ≤ ‖β i‖
    exact hβ.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun j => hmax j (Finset.mem_univ _)))
  apply (measure_mono hsub).trans
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin 3, ENNReal.ofReal (C*Real.exp (-c*R^2)) := by
      apply Finset.sum_le_sum
      intro j _
      have hm := measurePreserving_eval (fun _ : Fin 3 => bridgeLaw) j
      have hs : MeasurableSet {b : C(Time,ℝ) | R ≤ ‖b‖} :=
        measurableSet_le measurable_const (by fun_prop)
      exact (hm.measure_preimage hs.nullMeasurableSet).trans_le (hbound R hR)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show (↑(3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
        ←ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring

theorem incrementSize_le_noise_norm (β : Bridge.Noise) :
    incrementSize (0 : Time) 1 β ≤ 6*‖β‖ := by
  have hb (j : Fin 3) : ‖incrementMap 0 1 (β j)‖ ≤ 2*‖β‖ := by
    apply (ContinuousMap.norm_le (incrementMap 0 1 (β j))
      (by positivity : (0 : ℝ) ≤ 2*‖β‖)).mpr
    intro s
    rw [incrementMap_apply]
    apply (norm_sub_le _ _).trans
    have h1 := (ContinuousMap.norm_coe_le_norm (β j)
      (suffixTime 0 (prefixTime 1 s))).trans (norm_le_pi_norm β j)
    have h2 := (ContinuousMap.norm_coe_le_norm (β j) 0).trans (norm_le_pi_norm β j)
    linarith
  calc
    _ ≤ ∑ _j : Fin 3, 2*‖β‖ := Finset.sum_le_sum (fun j _ => hb j)
    _ = _ := by simp; ring

theorem confinement_fluctuation_tail :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 < t →
      Bridge.law {β | (1/3 : ℝ) ≤ incrementFluctuation t 1 0 1 β} ≤
        ENNReal.ofReal (C*Real.exp (-c/t)) := by
  obtain ⟨C,c,hC,hc,hbound⟩ := bridgeNoise_gaussian_tail
  refine ⟨C,c/648,hC,by positivity,?_⟩
  intro t ht
  have hs : 0 < Real.sqrt (2*t) := Real.sqrt_pos.mpr (by positivity)
  have hsub : {β : Bridge.Noise | (1/3 : ℝ) ≤ incrementFluctuation t 1 0 1 β} ⊆
      {β | 1/(18*Real.sqrt (2*t)) ≤ ‖β‖} := by
    intro β hβ
    apply (div_le_iff₀ (by positivity : 0 < 18*Real.sqrt (2*t))).mpr
    have hh := mul_le_mul_of_nonneg_left (incrementSize_le_noise_norm β) hs.le
    change (1/3 : ℝ) ≤ Real.sqrt (2*t)/1*incrementSize 0 1 β at hβ
    rw [div_one] at hβ
    nlinarith
  apply (measure_mono hsub).trans
  convert hbound (1/(18*Real.sqrt (2*t))) (by positivity) using 2
  congr 2
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*t)]
  field_simp
  <;> ring

def windowConstant (b : ℝ) : ℝ :=
  (3^72*3*2^73 : ℝ)*(128/b^2)^36*normPowerMean 72/(1/12 : ℝ)^72

theorem windowConstant_nonneg (b : ℝ) : 0 ≤ windowConstant b := by
  unfold windowConstant
  have h := normPowerMean_nonneg 72
  positivity

set_option maxRecDepth 4096 in
theorem window_moment72 {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t)
    (w : Time) (hw : t*w.val = D⁻¹) :
    ENNReal.ofReal (scaleMoment 72 t (b*D^(-(1/3):ℝ)/8) 0 w)/
      ENNReal.ofReal (1/12 : ℝ)^72 = ENNReal.ofReal (windowConstant b*D^(-12:ℝ)) := by
  have hpower : D⁻¹/(D^(-(1/3):ℝ))^2 = D^(-(1/3):ℝ) := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hD.le]
    rw [←Real.rpow_neg_one, ←Real.rpow_sub hD]
    norm_num
  have hsquare : (Real.sqrt (2*t*(1-((0 : Time) : ℝ))*w.val)/
      (b*D^(-(1/3):ℝ)/8))^2 = (128/b^2)*D^(-(1/3):ℝ) := by
    simp only [show ((0 : Time) : ℝ) = 0 from rfl, sub_zero, mul_one]
    rw [div_pow, Real.sq_sqrt
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.le) w.property.1)]
    calc
      _ = (128/b^2)*(D⁻¹/(D^(-(1/3):ℝ))^2) := by
        rw [show 2*t*w.val = 2*D⁻¹ by linarith [hw]]
        field_simp
        <;> ring
      _ = _ := by rw [hpower]
  have hpow : (D^(-(1/3):ℝ))^36 = D^(-12:ℝ) := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hD.le]
    norm_num
  have hratio : (Real.sqrt (2*t*(1-((0 : Time) : ℝ))*w.val)/
      (b*D^(-(1/3):ℝ)/8))^72 = (128/b^2)^36*D^(-12:ℝ) := by
    calc
      _ = ((Real.sqrt (2*t*(1-((0 : Time) : ℝ))*w.val)/
          (b*D^(-(1/3):ℝ)/8))^2)^36 := by rw [←pow_mul]
      _ = _ := by rw [hsquare, mul_pow, hpow]
  rw [←ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/12),
    ←ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (1/12 : ℝ)^72)]
  congr 1
  unfold scaleMoment windowConstant
  rw [hratio]
  ring

theorem trial_cutoff_detailed_bound {c Cconf cconf : ℝ} {M : ℝ≥0∞}
    (htail : ∀ R : ℝ, 0 ≤ R → wiener {β | R ≤ ‖β‖} ≤
      M*ENNReal.ofReal (Real.exp (-c*R^2)))
    (hconf : ∀ t : ℝ, 0 < t → Bridge.law
      {β | (1/3 : ℝ) ≤ incrementFluctuation t 1 0 1 β} ≤
        ENNReal.ofReal (Cconf*Real.exp (-cconf/t)))
    (L : Length) (n : ℕ) (hn : 0 < n) {t r R B C S : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hτ : t/(n : ℝ) ≤ r^2)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C) (hS : 0 < S)
    (y z u v : Point) (w : Time) (hy : ‖y-v‖ ≤ 3) (hz : ‖z-v‖ ≤ 3) (hu : ‖u-v‖ ≤ 3)
    (hdu : ‖u-y‖ ≤ C) (hdz : ‖u-z‖ ≤ C)
    (hdrift : (C+Real.sqrt (2*t)*B)/(n : ℝ) ≤ r) (hsmall : R*r < L.val/2)
    (hwindow : w.val*C ≤ S/12) :
    trialKernel t y z u {f | ¬TrialCutoff L n r (3*(1+R))
      (64*(meanCost+1)) w S v f} ≤
      2*((n : ℝ≥0∞)*(3*M*ENNReal.ofReal (Real.exp (-c*(R/36)^2)))+
        ENNReal.ofReal (Real.exp (-(n : ℝ)/((1+R)^3)))+
        3*(M*ENNReal.ofReal (Real.exp (-c*B^2)))+
        ENNReal.ofReal (scaleMoment 72 t S 0 w)/ENNReal.ofReal (1/12 : ℝ)^72+
        ENNReal.ofReal (Cconf*Real.exp (-cconf/t))) := by
  apply (trial_cutoff_failure L n hr y z u v w hy hz hu).trans
  have h (x : Point) (hx : ‖u-x‖ ≤ C) :=
    (leg_failure_le n t r (3*(1+R)) (64*(meanCost+1)) S x u w).trans
      (add_le_add (add_le_add
        (strong_leg_mesh_tail htail L n hn ht hr hτ hR hB x u hx hdrift hsmall)
        (leg_window_tail ht.le hS hC x u hx w hwindow 72 (by norm_num)))
        (hconf t ht))
  exact (add_le_add (h y hdu) (h z hdz)).trans_eq (by rw [two_mul])

def meshError (Cn M c a D : ℝ) : ℝ :=
  Cn*D^2*(3*M)*Real.exp (-(c/46656)*D^(1/6:ℝ))+
    Real.exp (-(a/8)*D)+3*M*Real.exp (-c*D^(1/6:ℝ))

theorem meshError_decay (Cn M : ℝ) {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun D : ℝ => D^(12 : ℝ)*meshError Cn M c a D) atTop (𝓝 0) := by
  have h1 := (stretched_exp_decay (12+2) (by positivity : 0 < c/46656)
    (by norm_num : (0 : ℝ) < 1/6)).const_mul (Cn*(3*M))
  have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 12 (a/8) (by positivity)
  have h3 := (stretched_exp_decay 12 hc (by norm_num : (0 : ℝ) < 1/6)).const_mul (3*M)
  have h := (h1.add h2).add h3
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  dsimp [meshError]
  rw [Real.rpow_add hD, Real.rpow_two]
  ring

theorem meshError_scalar_bound {D Cn M c a : ℝ} {n : ℕ} (hD : 1 ≤ D)
    (hM : 0 ≤ M) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hnlo : a*D^2 ≤ (n : ℝ)) (hnhi : (n : ℝ) ≤ Cn*D^2) :
    (n : ℝ)*(3*M*Real.exp (-c*((D^(1/12:ℝ)/6)/36)^2))+
      Real.exp (-(n : ℝ)/((1+D^(1/12:ℝ)/6)^3))+
      3*(M*Real.exp (-c*(D^(1/12:ℝ))^2)) ≤ meshError Cn M c a D := by
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hp : (D^(1/12:ℝ))^2 = D^(1/6:ℝ) := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hDp.le]
    norm_num
  have hs : ((D^(1/12:ℝ)/6)/36)^2 = D^(1/6:ℝ)/46656 := by
    rw [div_pow, div_pow, hp]
    ring
  have hden : 0 < (1+D^(1/12:ℝ)/6)^3 := by positivity
  have hdenb : (1+D^(1/12:ℝ)/6)^3 ≤ 8*D := by
    exact (pow_le_pow_left₀ (by positivity) (by
      have : 0 ≤ D^(1/12:ℝ) := by positivity
      linarith : 1+D^(1/12:ℝ)/6 ≤ 1+D^(1/12:ℝ)) 3).trans
        (regularScale_denominator hD)
  have hexp : Real.exp (-(n : ℝ)/((1+D^(1/12:ℝ)/6)^3)) ≤
      Real.exp (-(a/8)*D) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    have hh : a/8*D ≤ (n : ℝ)/((1+D^(1/12:ℝ)/6)^3) := by
      apply (le_div_iff₀ hden).mpr
      calc
        _ ≤ (a/8*D)*(8*D) := mul_le_mul_of_nonneg_left hdenb (by positivity)
        _ = a*D^2 := by ring
        _ ≤ _ := hnlo
    linarith
  rw [hs, hp]
  have hfirst : (n : ℝ)*(3*M*Real.exp (-c*(D^(1/6:ℝ)/46656))) ≤
      Cn*D^2*(3*M)*Real.exp (-(c/46656)*D^(1/6:ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right hnhi
      (by positivity : 0 ≤ 3*M*Real.exp (-c*(D^(1/6:ℝ)/46656)))
    simpa only [show -c*(D^(1/6:ℝ)/46656) = -(c/46656)*D^(1/6:ℝ) by ring,
      mul_assoc] using hh
  unfold meshError
  linarith

end SFLean.Full.W.F2LTO010
