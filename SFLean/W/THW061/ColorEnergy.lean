module

public import SFLean.Full.Thermal.Spatial.Localization
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW061

open Thermal.Energy Thermal.Spatial

theorem functional_add_entropy (p : Parameters) {J : ℕ}
    (W : Point → ℝ) (σ : State p.geometry J) :
    functional p W σ + p.T * entropy σ =
      stateKinetic σ - expect σ (particleSum W) := by
  unfold functional
  ring

theorem color_functional_add_entropy (p : Parameters) {J : ℕ}
    (W : Point → ℝ) (l : LocalizationData p.geometry J) :
    (∑ j, l.weight j * (functional p W (l.inside j) +
      functional p W (l.outside j) +
      p.T * (entropy (l.inside j) + entropy (l.outside j)))) =
    (∑ j, l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j))) -
      ∑ j, l.weight j * (expect (l.inside j) (particleSum W) +
        expect (l.outside j) (particleSum W)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold functional
  ring

theorem maskCost_nonneg (m : Masks) (x : Point) : 0 ≤ maskCost m x := by
  unfold maskCost
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem maskCost_measurable (m : Masks) : Measurable (maskCost m) := by
  unfold maskCost
  fun_prop

theorem maskCost_le (m : Masks) (L : NNReal) (hi : LipschitzWith L m.inside)
    (ho : LipschitzWith L m.outside) (x : Point) : maskCost m x ≤ 6 * (L : ℝ) ^ 2 := by
  have hb (f : Point → ℝ) (hf : LipschitzWith L f) (c : Fin 3) :
      ‖fderiv ℝ f x (Pi.single c 1)‖ ≤ (L : ℝ) := by
    calc
      _ ≤ ‖fderiv ℝ f x‖ * ‖Pi.single c (1 : ℝ)‖ :=
        (fderiv ℝ f x).le_opNorm _
      _ = ‖fderiv ℝ f x‖ := by simp [Pi.norm_single]
      _ ≤ L := norm_fderiv_le_of_lipschitz ℝ hf
  unfold maskCost
  calc
    _ ≤ (∑ _c : Fin 3, (L : ℝ)^2) + ∑ _c : Fin 3, (L : ℝ)^2 :=
      add_le_add (Finset.sum_le_sum fun c _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hb _ hi c) 2)
        (Finset.sum_le_sum fun c _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hb _ ho c) 2)
    _ = 6 * (L : ℝ)^2 := by norm_num; ring

theorem mask_derivative_cancel (m : Masks)
    (hp : ∀ x, m.inside x ^ 2 + m.outside x ^ 2 = 1)
    (x v : Point) (hi : DifferentiableAt ℝ m.inside x)
    (ho : DifferentiableAt ℝ m.outside x) :
    m.inside x * fderiv ℝ m.inside x v +
      m.outside x * fderiv ℝ m.outside x v = 0 := by
  have hsum := (hi.hasFDerivAt.pow 2).add (ho.hasFDerivAt.pow 2)
  change HasFDerivAt (fun y => m.inside y ^ 2 + m.outside y ^ 2) _ x at hsum
  have heq : (fun y => m.inside y ^ 2 + m.outside y ^ 2) = fun _ => 1 := funext hp
  rw [heq] at hsum
  have hz := hsum.unique (hasFDerivAt_const (1 : ℝ) x)
  have hv := congrArg (fun A : Point →L[ℝ] ℝ => A v) hz
  norm_num [smul_eq_mul] at hv
  linarith

theorem mask_direction_ims (m : Masks)
    (hp : ∀ x, m.inside x ^ 2 + m.outside x ^ 2 = 1)
    (x d : Point) (hi : DifferentiableAt ℝ m.inside x)
    (ho : DifferentiableAt ℝ m.outside x) (u v : ℂ) :
    ‖(m.inside x : ℂ) * v + (fderiv ℝ m.inside x d : ℂ) * u‖ ^ 2 +
      ‖(m.outside x : ℂ) * v + (fderiv ℝ m.outside x d : ℂ) * u‖ ^ 2 =
      ‖v‖ ^ 2 + ((fderiv ℝ m.inside x d) ^ 2 +
        (fderiv ℝ m.outside x d) ^ 2) * ‖u‖ ^ 2 := by
  let w : Bool → ℂ := fun b => if b then m.inside x else m.outside x
  let dw : Bool → ℂ := fun b =>
    if b then fderiv ℝ m.inside x d else fderiv ℝ m.outside x d
  have hnorm : ∑ b, ‖w b‖ ^ 2 = 1 := by
    simpa [w, Fintype.sum_bool, Complex.norm_real, Real.norm_eq_abs, sq_abs, add_comm]
      using hp x
  have hcross : ∑ b, w b * star (dw b) = 0 := by
    have hc := mask_derivative_cancel m hp x d hi ho
    simpa [w, dw, Fintype.sum_bool, add_comm, ← Complex.ofReal_mul,
      ← Complex.ofReal_add] using congrArg Complex.ofReal hc
  have hims := OAI.HardSphere.scalar_partition_ims w dw u v hnorm hcross
  simp only [w, dw, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, norm_mul,
    mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hims
  nlinarith only [hims]

theorem mask_ims (m : Masks)
    (hp : ∀ x, m.inside x ^ 2 + m.outside x ^ 2 = 1)
    (x : Point) (hi : DifferentiableAt ℝ m.inside x)
    (ho : DifferentiableAt ℝ m.outside x) (u : ℂ) (v : Fin 3 → ℂ) :
    (∑ c, ‖(m.inside x : ℂ) * v c +
      (fderiv ℝ m.inside x (Pi.single c 1) : ℂ) * u‖ ^ 2) +
    (∑ c, ‖(m.outside x : ℂ) * v c +
      (fderiv ℝ m.outside x (Pi.single c 1) : ℂ) * u‖ ^ 2) =
      (∑ c, ‖v c‖ ^ 2) + maskCost m x * ‖u‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ c, (‖v c‖ ^ 2 + ((fderiv ℝ m.inside x (Pi.single c 1)) ^ 2 +
        (fderiv ℝ m.outside x (Pi.single c 1)) ^ 2) * ‖u‖ ^ 2) :=
      Finset.sum_congr rfl fun c _ => mask_direction_ims m hp x (Pi.single c 1) hi ho u (v c)
    _ = _ := by
      simp only [maskCost, Real.norm_eq_abs, sq_abs, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul]

theorem pointLaw_absolutelyContinuous (g : Geometry) : pointLaw g ≪ euclideanLaw := by
  have : Measure.IsAddHaarMeasure realLaw := by unfold realLaw; infer_instance
  cases g with
  | torus L =>
      change (Measure.pi fun _ : Fin 3 => realLaw.restrict (Ico 0 L.val)) ≪
        Measure.pi (fun _ : Fin 3 => realLaw)
      rw [← Measure.restrict_pi_pi]
      exact Measure.absolutelyContinuous_restrict
  | container U => exact Measure.AbsolutelyContinuous.rfl

theorem masksValid_ae_differentiable (g : Geometry) (O : Set Point)
    (m : Masks) (hm : masksValid g O m) :
    ∀ᵐ x ∂pointLaw g, DifferentiableAt ℝ m.inside x ∧ DifferentiableAt ℝ m.outside x := by
  have : Measure.IsAddHaarMeasure realLaw := by unfold realLaw; infer_instance
  have : Measure.IsAddHaarMeasure euclideanLaw := by unfold euclideanLaw; infer_instance
  obtain ⟨L, hi, ho⟩ := hm.1
  exact (pointLaw_absolutelyContinuous g).ae_le
    (hi.ae_differentiableAt.and ho.ae_differentiableAt)

theorem masksValid_positionLaw_ae_differentiable {g : Geometry} {J : ℕ}
    (σ : State g J) (O : Set Point) (m : Masks) (hm : masksValid g O m) :
    ∀ᵐ X ∂positionLaw σ, ∀ i, DifferentiableAt ℝ m.inside (X i) ∧
      DifferentiableAt ℝ m.outside (X i) := by
  have : Measure.IsAddHaarMeasure realLaw := by unfold realLaw; infer_instance
  have : SigmaFinite (pointLaw g) := by
    cases g <;> dsimp [pointLaw, euclideanLaw] <;> infer_instance
  apply (withDensity_absolutelyContinuous (configLaw g J) _).ae_le
  exact Filter.eventually_all.2 fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin J => pointLaw g) (i := i)).eventually
      (masksValid_ae_differentiable g O m hm)

theorem stateValid_positionLaw_probability {g : Geometry} {J : ℕ}
    (σ : State g J) (r : ℝ) (O : Set Point) (hσ : stateValid r O σ) :
    IsProbabilityMeasure (positionLaw σ) := by
  constructor
  rw [positionLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_tsum]
  · have he (k : ℕ) :
        (∫⁻ X, ENNReal.ofReal (σ.weight k * ‖(σ.vector k).1 X‖ ^ 2)
          ∂configLaw g J) = ENNReal.ofReal (σ.weight k) := by
      by_cases hw : 0 < σ.weight k
      · simp_rw [ENNReal.ofReal_mul (hσ.1 k)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hnorm : (∫⁻ X, ENNReal.ofReal (‖(σ.vector k).1 X‖ ^ 2)
            ∂configLaw g J) = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((Lp.memLp (σ.vector k).1).integrable_norm_pow (by norm_num))
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
          rw [← OAI.IndicatorStrong.norm_sq_integral, (hσ.2.2.1 k hw).2]
          norm_num
        rw [hnorm, mul_one]
      · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hw) (hσ.1 k)
        simp [hz]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg hσ.1 hσ.2.1.summable,
      hσ.2.1.tsum_eq, ENNReal.ofReal_one]
  · intro k
    exact ((Lp.aestronglyMeasurable (σ.vector k).1).norm.pow 2).aemeasurable.const_mul
      (σ.weight k) |>.ennreal_ofReal

theorem particleSum_maskCost_integrable {g : Geometry} {J : ℕ}
    (σ : State g J) (r : ℝ) (O : Set Point) (m : Masks)
    (hσ : stateValid r univ σ) (hm : masksValid g O m) :
    Integrable (particleSum (maskCost m)) (positionLaw σ) := by
  have := stateValid_positionLaw_probability σ r univ hσ
  obtain ⟨L, hi, ho⟩ := hm.1
  have hmeas : Measurable (particleSum (maskCost m) : Config J → ℝ) := by
    unfold particleSum
    exact Finset.measurable_sum _ fun i _ =>
      (maskCost_measurable m).comp (measurable_pi_apply i)
  apply (integrable_const ((J : ℝ) * (6 * (L : ℝ)^2))).mono'
    hmeas.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro X
  have hnonneg : 0 ≤ particleSum (maskCost m) X :=
    Finset.sum_nonneg fun _ _ => maskCost_nonneg m _
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc
    particleSum (maskCost m) X ≤ ∑ _i : Fin J, 6 * (L : ℝ)^2 :=
      Finset.sum_le_sum fun i _ => maskCost_le m L hi ho (X i)
    _ = (J : ℝ) * (6 * (L : ℝ)^2) := by simp

theorem FieldPairIntegrabilityStatement_holds : FieldPairIntegrabilityStatement := by
  intro g J W hW u v
  obtain ⟨M, _, hb⟩ := hW.2
  have hmeas : Measurable (fun X : Config J => (particleSum W X : ℂ)) := by
    apply Complex.measurable_ofReal.comp
    exact Finset.measurable_sum _ fun i _ => hW.1.comp (measurable_pi_apply i)
  have hbound (X : Config J) : ‖(particleSum W X : ℂ)‖ ≤ (J : ℝ) * M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (show 0 ≤ particleSum W X from Finset.sum_nonneg fun i _ => (hb (X i)).1)]
    calc
      particleSum W X ≤ ∑ _i : Fin J, M :=
        Finset.sum_le_sum fun i _ => (hb (X i)).2
      _ = (J : ℝ) * M := by simp
  have hi := (L2.integrable_inner (𝕜 := ℂ) v.1 u.1).bdd_mul hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
  convert hi using 1
  ext X
  simp only [RCLike.inner_apply, starRingEnd_apply]
  ring

theorem expect_zeroField {g : Geometry} {J : ℕ} (σ : State g J) :
    expect σ (particleSum (fun _ => 0)) = 0 := by
  simp [expect, particleSum]

theorem color_energy_balance_iff (p : Parameters) {J : ℕ} (σ : State p.geometry J)
    (m : Masks) (l : LocalizationData p.geometry J) (W : Point → ℝ) :
    (functional p W σ + expect σ (particleSum (maskCost m)) + p.T * entropy σ =
      ∑ j, l.weight j * (functional p W (l.inside j) + functional p W (l.outside j) +
        p.T * (entropy (l.inside j) + entropy (l.outside j)))) ↔
    stateKinetic σ + expect σ (particleSum (maskCost m)) - expect σ (particleSum W) =
      (∑ j, l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j))) -
        ∑ j, l.weight j * (expect (l.inside j) (particleSum W) +
          expect (l.outside j) (particleSum W)) := by
  rw [color_functional_add_entropy]
  have hleft : functional p W σ + expect σ (particleSum (maskCost m)) + p.T * entropy σ =
      stateKinetic σ + expect σ (particleSum (maskCost m)) - expect σ (particleSum W) := by
    unfold functional
    ring
  rw [hleft]

theorem colorEnergy_iff_balances (p : Parameters) :
    ColorEnergyStatement p ↔
      ∀ J O m (σ : State p.geometry J) l,
        masksValid p.geometry O m → stateValid (radius p) univ σ → finiteKinetic σ →
        localizationRelation σ m l → localizationValid p O l →
        stateKinetic σ + expect σ (particleSum (maskCost m)) =
          (∑ j, l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j))) ∧
        ∀ W, boundedField W → expect σ (particleSum W) =
          ∑ j, l.weight j * (expect (l.inside j) (particleSum W) +
            expect (l.outside j) (particleSum W)) := by
  constructor
  · intro he J O m σ l hm hσ hk hl hv
    have hzero : boundedField (fun _ : Point => 0) :=
      ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
    have hkin := (color_energy_balance_iff p σ m l (fun _ => 0)).mp
      (he J O m σ l (fun _ => 0) hm hσ hk hl hv hzero).2
    simp only [expect_zeroField, add_zero, mul_zero, Finset.sum_const_zero,
      sub_zero] at hkin
    refine ⟨hkin, ?_⟩
    intro W hW
    have hfield := (color_energy_balance_iff p σ m l W).mp
      (he J O m σ l W hm hσ hk hl hv hW).2
    linarith
  · intro hb J O m σ l W hm hσ hk hl hv hW
    refine ⟨particleSum_maskCost_integrable σ (radius p) O m hσ hm, ?_⟩
    apply (color_energy_balance_iff p σ m l W).mpr
    obtain ⟨hkin, hfield⟩ := hb J O m σ l hm hσ hk hl hv
    rw [hkin, hfield W hW]

end SFLean.Full.W.THW061
