module

public import SFLean.Full.Contrib.ACAL42.TraceStatements
public import SFLean.W.THW023.StateLaw
public import SFLean.W.THX005.FormEnergy

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.ACAL42
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem exponential_bound {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) :
    ∃ C : ℝ, 0 < C ∧ Measurable (fun X => Real.exp (2 * G X)) ∧
      ∀ X, |Real.exp (2 * G X)| ≤ C := by
  obtain ⟨_, _, ⟨L, hL⟩, M, hM⟩ := hG
  refine ⟨Real.exp (2 * M), Real.exp_pos _,
    (hL.continuous.measurable.const_mul 2).exp, ?_⟩
  intro X
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  linarith [(le_abs_self (G X)).trans (hM X)]

theorem gradient_bound {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, |gradientSq G X| ≤ C := by
  obtain ⟨_, _, ⟨L, hL⟩, _⟩ := hG
  refine ⟨(Fintype.card (Direction j) : ℝ) * (L : ℝ)^2, by positivity, ?_⟩
  intro X
  rw [abs_of_nonneg (THW076.gradientSq_nonneg G X)]
  exact THW076.gradientSq_le hL X

theorem expOnScalar_norm_sq {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Scalar g j) :
    ‖THW076.expOnScalar hG u‖^2 =
      ∫ X, Real.exp (2 * G X) * ‖u X‖^2 ∂configLaw g j := by
  rw [← THW023.scalar_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [THW076.expOnScalar_coe hG u] with X hX
  rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  norm_num

theorem weighted_norm_summable {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hs : Summable a) {u : ℕ → Scalar g j} (hu : ∀ k, ‖u k‖ = 1) :
    Summable (fun k => a k * ‖THW076.expOnScalar hG (u k)‖^2) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (ha k) (sq_nonneg _))
    (fun k => ?_) (hs.mul_right (‖THW076.expOnScalar hG‖^2))
  apply mul_le_mul_of_nonneg_left _ (ha k)
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa only [hu k, mul_one] using (THW076.expOnScalar hG).le_opNorm (u k)

theorem tiltMoment_pos {p : Parameters} {d : ThermalData p.geometry}
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    {G : Config p.N → ℝ} (hG : multiplierValid p.geometry p.N G) :
    0 < tiltMoment p d G := by
  have hzero : boundedField (fun _ : Point => 0) :=
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  have hg := (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) hzero).2.1
  have hprob := (THW023.StateLawStatement_holds _ _ _ _ _ hg).1
  let : IsProbabilityMeasure (equilibriumLaw p d) := hprob
  obtain ⟨C, _, hm, hC⟩ := exponential_bound hG
  have hi := ((THW023.StateLawStatement_holds _ _ _ _ _ hg).2 _ hm ⟨C, hC⟩).1
  exact integral_exp_pos hi

theorem weighted_product_summable {g : Geometry} {j : ℕ}
    {G : Config j → ℝ} (hG : multiplierValid g j G)
    {a e : ℕ → ℝ} {u v : ℕ → Jet g j}
    (ha : ∀ k, 0 ≤ a k) (hs : Summable a)
    (hu : ∀ k, ‖(u k).1‖ = 1)
    (he : ∀ k, e k = kinetic (u k))
    (hk : Summable (fun k => a k * kinetic (u k)))
    (hv : ∀ k, (v k).1 = THW076.expOnScalar hG (u k).1)
    (hi : ∀ k, kinetic (v k) = e k * ‖(v k).1‖^2 +
      ∫ X, gradientSq G X * Real.exp (2 * G X) * ‖(u k).1 X‖^2 ∂configLaw g j) :
    Summable (fun k => a k * (e k * ‖(v k).1‖^2)) ∧
    Summable (fun k => a k *
      ∫ X, gradientSq G X * Real.exp (2 * G X) * ‖(u k).1 X‖^2 ∂configLaw g j) ∧
    Summable (fun k => a k * kinetic (v k)) := by
  obtain ⟨C, _, hgrad⟩ := gradient_bound hG
  have hn : Summable (fun k => a k * ‖(v k).1‖^2) := by
    simpa only [hv] using weighted_norm_summable hG ha hs hu
  have hE : Summable (fun k => a k * (e k * ‖(v k).1‖^2)) := by
    apply Summable.of_nonneg_of_le
      (fun k => mul_nonneg (ha k) (mul_nonneg (he k ▸ kinetic_nonneg _) (sq_nonneg _)))
      (fun k => ?_) (hk.mul_right (‖THW076.expOnScalar hG‖^2))
    rw [he k]
    have hnorm : ‖(v k).1‖^2 ≤ ‖THW076.expOnScalar hG‖^2 := by
      rw [hv k]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [hu k, mul_one] using (THW076.expOnScalar hG).le_opNorm (u k).1
    nlinarith [mul_nonneg (ha k) (kinetic_nonneg (u k)),
      mul_le_mul_of_nonneg_left hnorm (mul_nonneg (ha k) (kinetic_nonneg (u k)))]
  have hD : Summable (fun k => a k *
      ∫ X, gradientSq G X * Real.exp (2 * G X) * ‖(u k).1 X‖^2 ∂configLaw g j) := by
    apply Summable.of_nonneg_of_le
      (fun k => mul_nonneg (ha k) (integral_nonneg fun X =>
        mul_nonneg (mul_nonneg (THW076.gradientSq_nonneg G X)
          (Real.exp_pos _).le) (sq_nonneg _))) (fun k => ?_) (hn.mul_right C)
    have hint := THW076.gradient_error_integrable hG (u k).1
    obtain ⟨B, _, hm, hB⟩ := exponential_bound hG
    have hexp := THW076.bounded_weight_integrable (u k).1 hm hB
    have hle : (∫ X, gradientSq G X * Real.exp (2 * G X) * ‖(u k).1 X‖^2
        ∂configLaw g j) ≤ C * ‖(v k).1‖^2 := by
      rw [hv k, expOnScalar_norm_sq, ← integral_const_mul]
      apply integral_mono hint (hexp.const_mul C)
      intro X
      have hbound := (le_abs_self (gradientSq G X)).trans (hgrad X)
      nlinarith [mul_nonneg (Real.exp_pos (2 * G X)).le (sq_nonneg ‖(u k).1 X‖),
        mul_le_mul_of_nonneg_right hbound
          (mul_nonneg (Real.exp_pos (2 * G X)).le (sq_nonneg ‖(u k).1 X‖))]
    nlinarith [mul_le_mul_of_nonneg_left hle (ha k)]
  refine ⟨hE, hD, ?_⟩
  convert hE.add hD using 1
  funext k
  rw [hi k, mul_add]

end SFLean.Full.W.ACAL42
