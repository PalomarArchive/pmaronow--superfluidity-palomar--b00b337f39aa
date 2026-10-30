module

public import SFLean.Full.Release.Winding.RealBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Moment transport and the sharp upper covariance bound under density convergence. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Release.Winding
open SFLean.Full.Defs.Paths

theorem weak_moment_transport :
    SFLean.Full.Challenge.Correspondence.Winding.WeakMomentTransportStatement := by
  intro a ρ β ha hρ N L hN hA hconv φ hφ ν hp hweak
  let r : ℕ → ℝ := fun k => (Real.sqrt (β.val * ρ * (L (φ k)).val))⁻¹
  let μ : ℕ → Measure R3 := fun k =>
    SFLean.Full.Winding.scaledLaw (N (φ k)) (L (φ k)) a β (r k)
  have hfinite (k : ℕ) := SFLean.Full.W.PATH035.ScaledLawTransportStatement_holds
    thm_id_subgaussian (N (φ k)) (L (φ k)) a β (r k) ⟨hN (φ k), ha, hA (φ k)⟩
  obtain ⟨C, hC, hbound⟩ := uniform_radial a ρ β hρ N L
    (fun k => ⟨hN k, ha, hA k⟩) hconv 4 (by norm_num)
  have hfour (k : ℕ) : SFLean.Full.Winding.radialMoment (μ k) id 4 ≤
      ENNReal.ofReal C := by
    unfold SFLean.Full.Winding.radialMoment μ SFLean.Full.Winding.scaledLaw
    rw [lintegral_map (by fun_prop)
      (SFLean.Full.Winding.scaled_measurable _ _ _
        (law_regularity _ _ a β (hN (φ k)) ha (hA (φ k))).2.2.2.1)]
    exact hbound (φ k)
  have hw : SFLean.Full.Winding.weaklyConverges μ ν := fun f => (hweak f).2.2
  obtain ⟨hLp, hmean, hprod⟩ := SFLean.Full.W.PATH034.WeakMomentTransportStatement_holds
    μ ν (fun k => (hfinite k).1) hp hw C hC hfour
  have hscaled (k : ℕ) := SFLean.Full.Winding.scaled_measurable (N (φ k)) (L (φ k))
    (r k) (law_regularity _ _ a β (hN (φ k)) ha (hA (φ k))).2.2.2.1
  have hLpSource (k : ℕ) : MemLp
      (SFLean.Full.Winding.scaledWinding (N (φ k)) (L (φ k)) (r k)) 2
      (bose (N (φ k)) (L (φ k)) a β) :=
    (law_regularity _ _ a β (hN (φ k)) ha (hA (φ k))).2.2.2.2.1.const_smul (r k)
  refine ⟨hLp, ?_, ?_⟩
  · intro i
    refine ⟨fun k => ?_, (hmean i).1, ?_⟩
    · let := (law_regularity _ _ a β (hN (φ k)) ha (hA (φ k))).2.2.1
      exact ((hLpSource k).eval_piLp i).integrable (by norm_num)
    · have heq (k : ℕ) : (∫ x : R3, x i ∂μ k) =
          ∫ s, SFLean.Full.Winding.scaledWinding (N (φ k)) (L (φ k)) (r k) s i
            ∂bose (N (φ k)) (L (φ k)) a β :=
        integral_map_of_stronglyMeasurable (hscaled k)
          (by fun_prop : StronglyMeasurable (fun x : R3 => x i))
      simpa only [heq, r, SFLean.Full.Winding.scaledWinding,
        SFLean.Full.Challenge.Correspondence.Winding.scaledWinding] using (hmean i).2
  · intro i j
    refine ⟨fun k => ((hLpSource k).eval_piLp i).integrable_mul
      ((hLpSource k).eval_piLp j), (hprod i j).1, ?_⟩
    have heq (k : ℕ) : (∫ x : R3, x i * x j ∂μ k) =
        ∫ s, SFLean.Full.Winding.scaledWinding (N (φ k)) (L (φ k)) (r k) s i *
          SFLean.Full.Winding.scaledWinding (N (φ k)) (L (φ k)) (r k) s j
          ∂bose (N (φ k)) (L (φ k)) a β :=
      integral_map_of_stronglyMeasurable (hscaled k)
        (by fun_prop : StronglyMeasurable (fun x : R3 => x i * x j))
    simpa only [heq, r, SFLean.Full.Winding.scaledWinding,
      SFLean.Full.Challenge.Correspondence.Winding.scaledWinding] using (hprod i j).2

theorem rayleigh_isotropic (M : Matrix (Fin 3) (Fin 3) ℝ) (v : ℝ)
    (hM : SFLean.Full.Winding.isotropic M v) (u : R3) :
    rayleigh M u = v * ‖u‖ ^ 2 := by
  change (∑ i, ∑ j, u i * M i j * u j) = v * ‖u‖ ^ 2
  change (∀ i j, M i j = if i = j then v else 0) at hM
  simp_rw [hM]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem scaled_variance_bound (N : ℕ) (L : Length) (a ρ : ℝ) (β : Duration)
    (hstd : SFLean.Full.Winding.Std N L a) (hρ : 0 < ρ) :
    (Real.sqrt (β.val * ρ * L.val))⁻¹ ^ 2 *
      variance (bose N L a β) (fun s => winding N L s 0) ≤
        2 * ((N : ℝ) / L.val ^ 3) / ρ := by
  have hv := ((thm_id_subgaussian N L a β hstd).2.2.2.2
    (EuclideanSpace.single 0 1)).2
  have he : SFLean.Full.Winding.directional N L (EuclideanSpace.single 0 1) =
      (fun s => winding N L s 0) := by
    funext s
    simp [SFLean.Full.Winding.directional, EuclideanSpace.inner_single_left]
  rw [he] at hv
  simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, one_pow, mul_one] at hv
  have hs : (Real.sqrt (β.val * ρ * L.val))⁻¹ ^ 2 = (β.val * ρ * L.val)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (le_of_lt (mul_pos (mul_pos β.property hρ) L.property))]
  calc
    _ ≤ (Real.sqrt (β.val * ρ * L.val))⁻¹ ^ 2 * SFLean.Full.Winding.sigmaSq N L β :=
      mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ = _ := by
      rw [hs]
      unfold SFLean.Full.Winding.sigmaSq
      field_simp [ne_of_gt β.property, ne_of_gt L.property, ne_of_gt hρ]

theorem scaling_weak_upper :
    SFLean.Full.Challenge.Correspondence.Winding.CorMainWindingScalingWeakUpperStatement := by
  intro a ρ β ha hρ N L hN hA hconv φ hφ ν hp hweak
  let := hp
  let r : ℕ → ℝ := fun k => (Real.sqrt (β.val * ρ * (L (φ k)).val))⁻¹
  let μ : ℕ → Measure R3 := fun k =>
    SFLean.Full.Winding.scaledLaw (N (φ k)) (L (φ k)) a β (r k)
  have hfinite (k : ℕ) := SFLean.Full.W.PATH035.ScaledLawTransportStatement_holds
    thm_id_subgaussian (N (φ k)) (L (φ k)) a β (r k) ⟨hN (φ k), ha, hA (φ k)⟩
  obtain ⟨hLp, hmean, hprod⟩ := weak_moment_transport
    a ρ β ha hρ N L hN hA hconv φ hφ ν hp hweak
  have hscaled (k : ℕ) := SFLean.Full.Winding.scaled_measurable (N (φ k)) (L (φ k))
    (r k) (law_regularity _ _ a β (hN (φ k)) ha (hA (φ k))).2.2.2.1
  have hfirst (i : Fin 3) : Tendsto (fun k => ∫ x : R3, x i ∂μ k)
      atTop (𝓝 (∫ x : R3, x i ∂ν)) := by
    have heq (k : ℕ) : (∫ x : R3, x i ∂μ k) =
        ∫ s, SFLean.Full.Challenge.Correspondence.Winding.scaledWinding
          (N (φ k)) (L (φ k)) β ρ s i ∂bose (N (φ k)) (L (φ k)) a β :=
      integral_map_of_stronglyMeasurable (hscaled k)
        (by fun_prop : StronglyMeasurable (fun x : R3 => x i))
    simpa only [heq] using (hmean i).2.2
  have hsecond (i j : Fin 3) : Tendsto (fun k => ∫ x : R3, x i * x j ∂μ k)
      atTop (𝓝 (∫ x : R3, x i * x j ∂ν)) := by
    have heq (k : ℕ) : (∫ x : R3, x i * x j ∂μ k) =
        ∫ s, SFLean.Full.Challenge.Correspondence.Winding.scaledWinding
          (N (φ k)) (L (φ k)) β ρ s i *
          SFLean.Full.Challenge.Correspondence.Winding.scaledWinding
          (N (φ k)) (L (φ k)) β ρ s j ∂bose (N (φ k)) (L (φ k)) a β :=
      integral_map_of_stronglyMeasurable (hscaled k)
        (by fun_prop : StronglyMeasurable (fun x : R3 => x i * x j))
    simpa only [heq] using (hprod i j).2.2
  have hcov := SFLean.Full.W.PATH036.covariance_tendsto μ ν
    (fun k => (hfinite k).1) hp (fun k => (hfinite k).2.2.1) hLp hfirst hsecond
  have hzero (i : Fin 3) : (∫ x : R3, x i ∂ν) = 0 := by
    have heq (k : ℕ) : (∫ x : R3, x i ∂μ k) = 0 := by
      let := (hfinite k).1
      change (∫ x : R3, (id x) i ∂SFLean.Full.Winding.scaledLaw
        (N (φ k)) (L (φ k)) a β (r k)) = 0
      rw [← eval_integral_piLp (fun j =>
        (((hfinite k).2.2.1).eval_piLp j).integrable (by norm_num))]
      simpa only [id_eq, PiLp.zero_apply] using
        congrArg (fun x : R3 => x i) (hfinite k).2.2.2.1
    have hz : Tendsto (fun k => ∫ x : R3, x i ∂μ k) atTop (𝓝 0) := by
      simp_rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hfirst i) hz
  have hiso : SFLean.Full.Winding.isotropic (covariance ν id) (covariance ν id 0 0) := by
    intro i j
    have heq (k : ℕ) : covariance (μ k) id i j =
        if i = j then covariance (μ k) id 0 0 else 0 := by
      rw [(hfinite k).2.2.2.2 i j, (hfinite k).2.2.2.2 0 0, ite_eq_left rfl]
    have ht : Tendsto (fun k => covariance (μ k) id i j) atTop
        (𝓝 (if i = j then covariance ν id 0 0 else 0)) := by
      simp_rw [heq]
      split_ifs
      · exact hcov 0 0
      · exact tendsto_const_nhds
    exact tendsto_nhds_unique (hcov i j) ht
  have hv : covariance ν id 0 0 ≤ 2 := by
    have hb (k : ℕ) : covariance (μ k) id 0 0 ≤
        2 * ((N (φ k) : ℝ) / (L (φ k)).val ^ 3) / ρ := by
      rw [(hfinite k).2.2.2.2 0 0, ite_eq_left rfl]
      exact scaled_variance_bound _ _ a ρ β ⟨hN (φ k), ha, hA (φ k)⟩ hρ
    have hdens := hconv.comp hφ.tendsto_atTop
    have ht : Tendsto (fun k => 2 * ((N (φ k) : ℝ) / (L (φ k)).val ^ 3) / ρ)
        atTop (𝓝 (2 : ℝ)) := by
      simpa only [Function.comp_apply, mul_div_cancel_right₀ _ hρ.ne'] using
        (tendsto_const_nhds.mul hdens).div_const ρ
    exact le_of_tendsto_of_tendsto (hcov 0 0) ht (Eventually.of_forall hb)
  refine ⟨hLp, hLp.integrable (by norm_num), ?_, ?_⟩
  · ext i
    rw [eval_integral_piLp (fun j => (hLp.eval_piLp j).integrable (by norm_num)), hzero i]
    rfl
  · intro u
    change rayleigh (covariance ν id) u ≤ 2 * ‖u‖ ^ 2
    rw [rayleigh_isotropic _ _ hiso]
    exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)

end SFLean.Full.Release.Winding
