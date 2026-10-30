module

public import SFLean.Full.Contrib.ACAL38.TraceBounds
public import SFLean.W.RESID02.KineticOrder
public import SFLean.W.RESID02.KernelComposition

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.RESID02

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem halfKernel_measurable (g : Geometry) (j : ℕ) (ρ : State g j) :
    Measurable (fun Q : Config j × Config j => halfKernel ρ Q.1 Q.2) :=
  Measurable.tsum (fun k => rootTerm_measurable ρ k)

theorem halfKernel_star {g : Geometry} {j : ℕ} (ρ : State g j) (x y : Config j) :
    star (halfKernel ρ x y) = halfKernel ρ y x := by
  rw [halfKernel, tsum_star, halfKernel]
  apply tsum_congr
  intro k
  simp only [star_mul, star_star,
    show ∀ x : ℝ, star (x : ℂ) = (x : ℂ) from fun x => Complex.conj_ofReal x]
  ring

theorem scalar_sandwich_diagonal (z : ℂ) (a : ℝ) :
    star z * (a : ℂ) * z = ((a * ‖z‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = (a : ℂ) * (star z * z) := by ring
    _ = _ := by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]

theorem exp_weight_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (G : X → ℝ) (hG : Measurable G) (M : ℝ) (hM : ∀ x, G x ≤ M)
    (u : Lp ℂ 2 μ) :
    Integrable (fun x => Real.exp (2 * G x) * ‖u x‖ ^ 2) μ ∧
      (∫ x, Real.exp (2 * G x) * ‖u x‖ ^ 2 ∂μ) ≤ Real.exp (2 * M) * ‖u‖ ^ 2 := by
  have hu : Integrable (fun x => ‖u x‖ ^ 2) μ :=
    (Lp.memLp u).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hb : Integrable (fun x => Real.exp (2 * M) * ‖u x‖ ^ 2) μ := hu.const_mul _
  have hm := (hG.const_mul 2).exp.mul ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2)
  have hle (x : X) : Real.exp (2 * G x) * ‖u x‖ ^ 2 ≤
      Real.exp (2 * M) * ‖u x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hM x])) (sq_nonneg _)
  have hi : Integrable (fun x => Real.exp (2 * G x) * ‖u x‖ ^ 2) μ :=
    hb.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      exact hle x))
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, Real.exp (2 * M) * ‖u x‖ ^ 2 ∂μ := integral_mono hi hb hle
    _ = _ := by rw [integral_const_mul, l2norm_integral]

set_option maxHeartbeats 1600000 in
theorem HalfKernelSandwichTraceBoundStatement_holds :
    SFLean.Full.Contrib.ACAL38.HalfKernelSandwichTraceBoundStatement := by
  intro g hg r j ρ τ hρ hk hτ A B hB hBB hA hp G M Z hG hM hZ hkernel s
  have := THX002.configLaw_sigmaFinite g j
  have hsρ : spectralStateValid ρ :=
    ⟨hρ.1, hρ.2.1, fun k hk => (hρ.2.2.1 k hk).2, hρ.2.2.2⟩
  have hsτ : spectralStateValid τ :=
    ⟨hτ.1, hτ.2.1, fun k hk => (hτ.2.2.1 k hk).2, hτ.2.2.2⟩
  let K : Config j × Config j → ℂ := fun Q => halfKernel ρ Q.1 Q.2
  let w : Config j → ℂ := fun x => (Real.exp (2 * G x) : ℂ)
  have hK : Measurable K := halfKernel_measurable g j ρ
  have hK2 : MemLp K 2 ((configLaw g j).prod (configLaw g j)) := halfKernel_memLp hsρ
  have hw : Measurable w := (hG.const_mul 2).exp.complex_ofReal
  have hwbound (x : Config j) : ‖w x‖ ≤ Real.exp (2 * M) := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [hM x])
  have he : ∀ᵐ Q ∂(configLaw g j).prod (configLaw g j),
      stateKernel τ Q.1 Q.2 =
        (∫ z, K (Q.1, z) * w z * K (z, Q.2) ∂configLaw g j) / (Z : ℂ) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (THX002.stateKernel_measurable τ) ((kernel_composition_measurable hK hw).div_const _))).mpr
    filter_upwards [hkernel] with x hx
    filter_upwards [hx] with y hy
    exact hy.2
  apply finite_kinetic_le_of_pair_order hg hρ hk hτ (Real.exp (2 * M) / Z) ?_ s
  intro u
  have hpair : statePair τ u u =
      ((∫ x, Real.exp (2 * G x) * ‖B u x‖ ^ 2 ∂configLaw g j : ℝ) : ℂ) / (Z : ℂ) := by
    calc
      _ = (∫ Q : Config j × Config j, star (u Q.1) *
          (∫ z, K (Q.1, z) * w z * K (z, Q.2) ∂configLaw g j) * u Q.2
          ∂(configLaw g j).prod (configLaw g j)) / (Z : ℂ) := by
        rw [THX002.statePair_kernel_integral hsτ, ← integral_div]
        apply integral_congr_ae
        filter_upwards [he] with Q hQ
        rw [hQ]
        ring
      _ = _ := by
        rw [kernel_sandwich_pair hK hK2 (halfKernel_star ρ) B hp hw
          (Real.exp (2 * M)) hwbound u u]
        simp_rw [w, scalar_sandwich_diagonal]
        rw [integral_complex_ofReal]
  have hn : ‖B u‖ ^ 2 = (statePair ρ u u).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hB.inner_left_eq_inner_right,
      ← ContinuousLinearMap.comp_apply, hBB, hA]
    rfl
  rw [hpair, ← Complex.ofReal_div, Complex.ofReal_re]
  calc
    _ ≤ (Real.exp (2 * M) * ‖B u‖ ^ 2) / Z :=
      div_le_div_of_nonneg_right (exp_weight_integral G hG M hM (B u)).2 hZ.le
    _ = _ := by rw [hn]; ring

end SFLean.Full.W.RESID02
