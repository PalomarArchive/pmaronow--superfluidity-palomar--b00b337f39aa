module

public import SFLean.W.PATH002.Moments

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH002
open SFLean.Full.Defs.Paths

def dyadicEnergy (m : ℕ) (z : C(Time, R3)) : ℝ :=
  ∑ k : Fin (2^m), ‖z (meshTime m (k.val+1)) - z (meshTime m k.val)‖ ^ 2

lemma meshTime_double (m k : ℕ) : meshTime (m+1) (2*k) = meshTime m k := by
  ext
  simp only [meshTime, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  congr 1
  field_simp

lemma midpoint_energy (P Q M : R3) :
    ‖M-P‖ ^ 2 + ‖Q-M‖ ^ 2 =
      (1/2 : ℝ) * ‖Q-P‖ ^ 2 + 2 * ‖M - (1/2 : ℝ) • (P+Q)‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  ring

lemma sum_even_odd (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (2*n), f k) =
      ∑ k ∈ Finset.range n, (f (2*k) + f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

lemma dyadicEnergy_succ (m : ℕ) (z : C(Time, R3)) :
    dyadicEnergy (m+1) z = (1/2 : ℝ) * dyadicEnergy m z +
      2 * ∑ k : Fin (2^m), ‖midpointResidual m z k‖ ^ 2 := by
  unfold dyadicEnergy midpointResidual midpointTime
  rw [Fin.sum_univ_eq_sum_range (fun k => ‖z (meshTime (m+1) (k+1)) -
    z (meshTime (m+1) k)‖ ^ 2) (2^(m+1))]
  rw [Fin.sum_univ_eq_sum_range (fun k => ‖z (meshTime m (k+1)) -
    z (meshTime m k)‖ ^ 2) (2^m)]
  rw [Fin.sum_univ_eq_sum_range (fun k => ‖z (meshTime (m+1) (2*k+1)) -
    (1/2 : ℝ) • (z (meshTime m k) + z (meshTime m (k+1)))‖ ^ 2) (2^m)]
  rw [show 2^(m+1) = 2 * 2^m by ring, sum_even_odd]
  have h (k : ℕ) : 2*k+1+1 = 2*(k+1) := by omega
  simp_rw [h, meshTime_double, midpoint_energy]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma singleBridge_probability (β : Duration) (x y : R3) :
    IsProbabilityMeasure (singleBridge β x y) := by
  let := (OAIBridge.euclidean_endpoint 1 β (fun _ => x) (fun _ => y)).1
  unfold singleBridge
  infer_instance

lemma continuous_dyadicVertices (m : ℕ) : Continuous (dyadicVertices m) := by
  unfold dyadicVertices
  fun_prop

lemma continuous_midpointResidual (m : ℕ) : Continuous (midpointResidual m) := by
  unfold midpointResidual
  fun_prop

lemma continuous_dyadicEnergy (m : ℕ) : Continuous (dyadicEnergy m) := by
  unfold dyadicEnergy
  fun_prop

lemma dyadicEnergy_nonneg (m : ℕ) (z : C(Time, R3)) : 0 ≤ dyadicEnergy m z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma midpointNoise_probability (β : Duration) (m : ℕ) :
    IsProbabilityMeasure (midpointNoiseLaw β m) := by
  unfold midpointNoiseLaw
  infer_instance

lemma midpointResidual_law (hmid : AreaMidpointStatement)
    (β : Duration) (x y : R3) (m : ℕ) :
    (singleBridge β x y).map (midpointResidual m) = midpointNoiseLaw β m := by
  let := singleBridge_probability β x y
  let := midpointNoise_probability β m
  have h := congrArg (fun μ => μ.map Prod.snd) (hmid β x y m)
  rw [Measure.map_map measurable_snd
    ((continuous_dyadicVertices m).prodMk (continuous_midpointResidual m)).measurable,
    Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

lemma midpointNoise_energy (β : Duration) (m : ℕ) :
    (∫⁻ z, ENNReal.ofReal (∑ k : Fin (2^m), ‖z k‖ ^ 2) ∂midpointNoiseLaw β m) =
      ENNReal.ofReal (3 * β.val / 2) := by
  change (∫⁻ z : Fin (2^m) → R3, ENNReal.ofReal (∑ k, ‖z k‖ ^ 2)
    ∂Measure.pi (fun _ => vectorGaussian (Real.toNNReal (β.val / (2 * (2 : ℝ)^m))))) = _
  rw [vectorGaussian_energy]
  congr 1
  rw [Real.coe_toNNReal _ (div_nonneg β.property.le (by positivity))]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

lemma midpointResidual_energy (hmid : AreaMidpointStatement)
    (β : Duration) (x y : R3) (m : ℕ) :
    (∫⁻ z, ENNReal.ofReal (∑ k : Fin (2^m), ‖midpointResidual m z k‖ ^ 2)
      ∂singleBridge β x y) = ENNReal.ofReal (3 * β.val / 2) := by
  calc
    _ = ∫⁻ η, ENNReal.ofReal (∑ k : Fin (2^m), ‖η k‖ ^ 2)
        ∂(singleBridge β x y).map (midpointResidual m) :=
      (lintegral_map (by fun_prop) (continuous_midpointResidual m).measurable).symm
    _ = _ := by rw [midpointResidual_law hmid, midpointNoise_energy]

lemma dyadicEnergy_integral_succ (hmid : AreaMidpointStatement)
    (β : Duration) (x y : R3) (m : ℕ) :
    (∫⁻ z, ENNReal.ofReal (dyadicEnergy (m+1) z) ∂singleBridge β x y) =
      ENNReal.ofReal (1/2 : ℝ) * (∫⁻ z, ENNReal.ofReal (dyadicEnergy m z) ∂singleBridge β x y) +
        ENNReal.ofReal (3 * β.val) := by
  have hn (z : C(Time, R3)) : 0 ≤ ∑ k : Fin (2^m), ‖midpointResidual m z k‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  simp_rw [dyadicEnergy_succ,
    ENNReal.ofReal_add (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (dyadicEnergy_nonneg m _))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hn _)),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [lintegral_add_left
      (f := fun z => ENNReal.ofReal (1/2 : ℝ) * ENNReal.ofReal (dyadicEnergy m z))
      (by unfold dyadicEnergy; fun_prop) _,
    lintegral_const_mul _ (continuous_dyadicEnergy m).measurable.ennreal_ofReal,
    lintegral_const_mul _ (by unfold midpointResidual; fun_prop), midpointResidual_energy hmid]
  congr 1
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

lemma dyadicEnergy_zero (z : C(Time, R3)) :
    dyadicEnergy 0 z = ‖z oneTime - z zeroTime‖ ^ 2 := by
  norm_num [dyadicEnergy, meshTime, oneTime, zeroTime]
  rfl

lemma singleBridge_endpoints (β : Duration) (x y : R3) :
    ∀ᵐ z ∂singleBridge β x y, z zeroTime = x ∧ z oneTime = y := by
  have h := (OAIBridge.euclidean_endpoint 1 β (fun _ => x) (fun _ => y)).2
  have hp : Continuous (fun z : ContainerPath 1 => containerParticlePath 1 z 0) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath 1 × Time => p.1 p.2 0)
    fun_prop
  unfold singleBridge
  apply (ae_map_iff hp.measurable.aemeasurable
    ((measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const))).2
  filter_upwards [h] with z hz
  exact ⟨congrArg (fun X : Start 1 => X 0) hz.1,
    congrArg (fun X : Start 1 => X 0) hz.2⟩

lemma dyadicEnergy_integral_zero (β : Duration) (x y : R3) :
    (∫⁻ z, ENNReal.ofReal (dyadicEnergy 0 z) ∂singleBridge β x y) =
      ENNReal.ofReal (‖y-x‖ ^ 2) := by
  let := singleBridge_probability β x y
  have heq : (fun z => ENNReal.ofReal (dyadicEnergy 0 z)) =ᵐ[singleBridge β x y]
      fun _ => ENNReal.ofReal (‖y-x‖ ^ 2) := by
    filter_upwards [singleBridge_endpoints β x y] with z hz
    rw [dyadicEnergy_zero, hz.1, hz.2]
  rw [lintegral_congr_ae heq]
  simp

lemma dyadicEnergy_bound (hmid : AreaMidpointStatement)
    (β : Duration) (x y : R3) (m : ℕ) :
    (∫⁻ z, ENNReal.ofReal (dyadicEnergy m z) ∂singleBridge β x y) ≤
      ENNReal.ofReal (‖y-x‖ ^ 2 + 6 * β.val) := by
  have hβ := β.property
  have hB : 0 ≤ ‖y-x‖ ^ 2 + 6 * β.val := by positivity
  induction m with
  | zero =>
    rw [dyadicEnergy_integral_zero]
    apply ENNReal.ofReal_le_ofReal
    linarith
  | succ m ih =>
    rw [dyadicEnergy_integral_succ hmid]
    calc
      _ ≤ ENNReal.ofReal (1/2 : ℝ) * ENNReal.ofReal (‖y-x‖ ^ 2 + 6 * β.val) +
          ENNReal.ofReal (3 * β.val) := add_le_add (mul_le_mul' le_rfl ih) le_rfl
      _ = ENNReal.ofReal ((1/2 : ℝ) * (‖y-x‖ ^ 2 + 6 * β.val) + 3 * β.val) := by
        rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hB) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
      _ ≤ ENNReal.ofReal (‖y-x‖ ^ 2 + 6 * β.val) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖y-x‖])

end SFLean.Full.W.PATH002
