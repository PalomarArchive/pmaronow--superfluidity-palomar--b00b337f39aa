module

public import SFLean.W.NIX033.TorusMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX033
open SFLean.Full.Operators SFLean.Full.Normal

def shift {N : ℕ} {L : Length} (p : Direction N) (X : Configuration N L) (t : ℝ) :
    Configuration N L := OAI.HardSphere.coordinateLine X p (t : AddCircle L.val)

theorem shift_zero {N : ℕ} {L : Length} (p : Direction N) (X : Configuration N L) :
    shift p X 0 = X := by
  simp [shift, OAI.HardSphere.coordinateLine]

theorem continuous_shift {N : ℕ} {L : Length} (p : Direction N) (t : ℝ) :
    Continuous (fun X : Configuration N L => shift p X t) :=
  continuous_id.add continuous_const

theorem shift_lift {N : ℕ} {L : Length} (p : Direction N) (X : Configuration N L) (t : ℝ) :
    project N L (representative N L X + t • (Pi.single p.1 (Pi.single p.2 1) : Lift N)) =
      shift p X t := OAI.HardSphere.project_coordinateLine X p t

theorem integral_shift {N : ℕ} {L : Length} (p : Direction N) (t : ℝ)
    (F : Configuration N L → ℂ) :
    (∫ X, F (shift p X t) ∂torusLaw N L) = ∫ X, F X ∂torusLaw N L := by
  let : (torusLaw N L).IsAddLeftInvariant := torusLaw_leftInvariant N L
  let : (torusLaw N L).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  exact integral_add_right_eq_self _ _

theorem integral_derivative_zero {N : ℕ} {L : Length} (p : Direction N)
    (F q : Configuration N L → ℂ) (hF : Continuous F) (B : ℝ)
    (hB : ∀ X t, ‖F (shift p X t) - F X‖ ≤ B * |t|)
    (hq : ∀ᵐ X ∂torusLaw N L, HasDerivAt (fun t => F (shift p X t)) (q X) 0) :
    (∫ X, q X ∂torusLaw N L) = 0 := by
  let : IsFiniteMeasure (torusLaw N L) := torusLaw_finite N L
  have hi : Integrable F (torusLaw N L) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let D : ℝ → Configuration N L → ℂ := fun t X => t⁻¹ • (F (shift p X t) - F X)
  have hdmeas : ∀ t, AEStronglyMeasurable (D t) (torusLaw N L) := by
    intro t
    exact (((hF.comp (continuous_shift p t)).sub hF).const_smul t⁻¹).aestronglyMeasurable
  have hdbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ X ∂torusLaw N L, ‖D t X‖ ≤ B := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    exact Filter.Eventually.of_forall fun X => by
      change ‖t⁻¹ • (F (shift p X t) - F X)‖ ≤ B
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      calc
        _ ≤ |t|⁻¹ * (B * |t|) := mul_le_mul_of_nonneg_left (hB X t) (by positivity)
        _ = B := by field_simp
  have hdlim : ∀ᵐ X ∂torusLaw N L, Tendsto (fun t => D t X) (𝓝[≠] 0) (𝓝 (q X)) := by
    filter_upwards [hq] with X hX
    simpa only [zero_add, shift_zero] using hX.tendsto_slope_zero
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun _ => B) (Filter.Eventually.of_forall hdmeas) hdbound (integrable_const B) hdlim
  have hid (t : ℝ) : (∫ X, D t X ∂torusLaw N L) = 0 := by
    have hit : Integrable (fun X => F (shift p X t)) (torusLaw N L) :=
      (hF.comp (continuous_shift p t)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [show D t = fun X => t⁻¹ • (F (shift p X t) - F X) from rfl,
      integral_smul, integral_sub hit hi,
      integral_shift, sub_self, smul_zero]
  exact tendsto_nhds_unique hlim (by simp only [hid]; exact tendsto_const_nhds)

theorem project_lipschitz (N : ℕ) (L : Length) : LipschitzWith 1 (project N L) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro c
  have h : dist ((X j c : ℝ) : AddCircle L.val) (Y j c : AddCircle L.val) ≤
      dist (X j c) (Y j c) := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, dist_eq_norm]
    exact QuotientAddGroup.norm_mk_le_norm
  exact h.trans ((dist_le_pi_dist _ _ c).trans (dist_le_pi_dist X Y j))

theorem norm_coordinate (N : ℕ) (p : Direction N) :
    ‖(Pi.single p.1 (Pi.single p.2 1) : Lift N)‖ ≤ 1 := by
  classical
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro c
  by_cases hj : j = p.1 <;> by_cases hc : c = p.2 <;>
    simp [Pi.single_apply, hj, hc]

theorem shift_distance {N : ℕ} {L : Length} (p : Direction N) (X : Configuration N L) (t : ℝ) :
    dist (shift p X t) X ≤ |t| := by
  have h := (project_lipschitz N L).dist_le_mul
    (representative N L X + t • (Pi.single p.1 (Pi.single p.2 1) : Lift N))
    (representative N L X)
  rw [shift_lift, project_representative] at h
  apply h.trans
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_left (norm_coordinate N p) (abs_nonneg t)).trans_eq (mul_one _)

def realGradient (N : ℕ) (L : Length) (f : Configuration N L → ℝ)
    (p : Direction N) (X : Configuration N L) : ℝ :=
  fderiv ℝ (fun Y : Lift N => f (project N L Y)) (representative N L X)
    (Pi.single p.1 (Pi.single p.2 1))

theorem measurable_realGradient (N : ℕ) (L : Length) (f : Configuration N L → ℝ)
    (p : Direction N) : Measurable (realGradient N L f p) :=
  (measurable_fderiv_apply_const ℝ _ _).comp (measurable_representative N L)

theorem realGradient_bound {N : ℕ} {L : Length} (f : Configuration N L → ℝ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (p : Direction N) (X : Configuration N L) :
    ‖realGradient N L f p X‖ ≤ K := by
  have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := representative N L X)
    (hf.comp (project_lipschitz N L))
  simp only [mul_one] at h
  change ‖fderiv ℝ (fun Y : Lift N => f (project N L Y)) (representative N L X)
    (Pi.single p.1 (Pi.single p.2 1))‖ ≤ K
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul h (norm_coordinate N p) (norm_nonneg _) K.coe_nonneg).trans_eq (mul_one _))

theorem realGradient_memLp {N : ℕ} {L : Length} (f : Configuration N L → ℝ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (p : Direction N) :
    MemLp (fun X => (realGradient N L f p X : ℂ)) 2 (torusLaw N L) := by
  let : IsFiniteMeasure (torusLaw N L) := torusLaw_finite N L
  apply MemLp.of_bound
    (Complex.measurable_ofReal.comp (measurable_realGradient N L f p)).aestronglyMeasurable K
  exact Filter.Eventually.of_forall fun X => by
    simpa only [Function.comp_apply, Complex.norm_real] using realGradient_bound f K hf p X

theorem realGradient_hasDerivAt {N : ℕ} {L : Length} (f : Configuration N L → ℝ)
    (K : ℝ≥0) (hf : LipschitzWith K f) :
    ∀ᵐ X ∂torusLaw N L, ∀ p : Direction N,
      HasDerivAt (fun t => (f (shift p X t) : ℂ)) (realGradient N L f p X : ℂ) 0 := by
  have hdiff := differentiable_lift_representative L f (K * 1) (hf.comp (project_lipschitz N L))
  filter_upwards [hdiff] with X hX
  intro p
  let e : Lift N := Pi.single p.1 (Pi.single p.2 1)
  have he : HasDerivAt (fun t : ℝ => representative N L X + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (representative N L X)
  have hX' : HasFDerivAt (fun Y : Lift N => f (project N L Y))
      (fderiv ℝ (fun Y : Lift N => f (project N L Y)) (representative N L X))
      (representative N L X + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero] using hX.hasFDerivAt
  have hh := hX'.comp_hasDerivAt 0 he
  dsimp only [Function.comp_def, e] at hh
  simp only [shift_lift] at hh
  exact hh.ofReal_comp

theorem smooth_test_hasDerivAt {N : ℕ} {L : Length} (τ : Configuration N L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project N L Y)))
    (p : Direction N) (X : Configuration N L) (t : ℝ) :
    HasDerivAt (fun s => τ (shift p X s)) (torusDerivative N L τ p (shift p X t)) t :=
  OAI.HardSphere.hasDerivAt_coordinateLine (hτ.differentiable (by simp)) X p t

theorem smooth_test_continuous {N : ℕ} {L : Length} (τ : Configuration N L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project N L Y))) :
    Continuous τ := OAI.HardSphere.continuous_of_continuous_lift hτ.continuous

theorem smooth_test_derivative_continuous {N : ℕ} {L : Length} (τ : Configuration N L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project N L Y)))
    (p : Direction N) : Continuous (torusDerivative N L τ p) :=
  OAI.HardSphere.continuous_coordDerivative hτ p

theorem bounded_real_weakGradient {N : ℕ} {L : Length} (f : Configuration N L → ℝ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (hb : ∀ X, ‖f X‖ ≤ 1) :
    HasWeakGradient N L (fun X => (f X : ℂ))
      (fun p => (realGradient_memLp f K hf p).toLp (fun X => (realGradient N L f p X : ℂ))) := by
  let : IsFiniteMeasure (torusLaw N L) := torusLaw_finite N L
  have hfc : Continuous (fun X => (f X : ℂ)) := Complex.continuous_ofReal.comp hf.continuous
  refine ⟨hfc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  intro τ hτ p
  have hτc := smooth_test_continuous τ hτ
  have hτdc := smooth_test_derivative_continuous τ hτ p
  have hτm : MemLp τ 2 (torusLaw N L) :=
    hτc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfirst : Integrable (fun X => (f X : ℂ) * torusDerivative N L τ p X) (torusLaw N L) :=
    (hfc.mul hτdc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsecond : Integrable (fun X => (realGradient N L f p X : ℂ) * τ X) (torusLaw N L) :=
    (realGradient_memLp f K hf p).integrable_mul hτm
  have hae : (fun X => (realGradient_memLp f K hf p).toLp
      (fun X => (realGradient N L f p X : ℂ)) X * τ X) =ᵐ[torusLaw N L]
      (fun X => (realGradient N L f p X : ℂ) * τ X) := by
    filter_upwards [(realGradient_memLp f K hf p).coeFn_toLp] with X hX
    rw [hX]
  refine ⟨hfirst, hsecond.congr hae.symm, ?_⟩
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ.image hτc).isBounded.exists_norm_le
  let B : ℝ := max B₀ 0
  have hB (X) : ‖τ X‖ ≤ B :=
    (hB₀ _ (mem_image_of_mem _ (mem_univ X))).trans (le_max_left _ _)
  obtain ⟨C₀, hC₀⟩ := (isCompact_univ.image hτdc).isBounded.exists_norm_le
  let C : ℝ≥0 := ⟨max C₀ 0, le_max_right _ _⟩
  have hC (X) : ‖torusDerivative N L τ p X‖ ≤ C :=
    (hC₀ _ (mem_image_of_mem _ (mem_univ X))).trans (le_max_left _ _)
  have hτlip (X : Configuration N L) : LipschitzWith C (fun t => τ (shift p X t)) := by
    apply lipschitzWith_of_nnnorm_deriv_le
    · exact fun t => (smooth_test_hasDerivAt τ hτ p X t).differentiableAt
    · intro t
      rw [(smooth_test_hasDerivAt τ hτ p X t).deriv]
      exact hC _
  have hnorm (X : Configuration N L) (t : ℝ) :
      ‖(f (shift p X t) : ℂ) * τ (shift p X t) - (f X : ℂ) * τ X‖ ≤
        ((K : ℝ) * B + C) * |t| := by
    have hdf : ‖((f (shift p X t) : ℝ) : ℂ) - (f X : ℂ)‖ ≤ K * |t| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
      exact (hf.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (shift_distance p X t) K.coe_nonneg)
    have hdτ : ‖τ (shift p X t) - τ X‖ ≤ (C : ℝ) * |t| := by
      simpa only [dist_eq_norm, shift_zero, Real.norm_eq_abs, sub_zero] using
        (hτlip X).dist_le_mul t 0
    calc
      _ = ‖((f (shift p X t) : ℂ) - (f X : ℂ)) * τ (shift p X t) +
          (f X : ℂ) * (τ (shift p X t) - τ X)‖ := by congr 1; ring
      _ ≤ ‖((f (shift p X t) : ℂ) - (f X : ℂ)) * τ (shift p X t)‖ +
          ‖(f X : ℂ) * (τ (shift p X t) - τ X)‖ := norm_add_le _ _
      _ ≤ ((K : ℝ) * |t|) * B + 1 * ((C : ℝ) * |t|) := by
        simp only [norm_mul, Complex.norm_real]
        exact add_le_add (mul_le_mul hdf (hB _) (norm_nonneg _) (by positivity))
          (mul_le_mul (hb X) hdτ (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  have hder : ∀ᵐ X ∂torusLaw N L, HasDerivAt
      (fun t => (f (shift p X t) : ℂ) * τ (shift p X t))
      ((realGradient N L f p X : ℂ) * τ X + (f X : ℂ) * torusDerivative N L τ p X) 0 := by
    filter_upwards [realGradient_hasDerivAt f K hf] with X hX
    convert! (hX p).mul (smooth_test_hasDerivAt τ hτ p X 0) using 1 <;>
      simp only [shift_zero, Pi.mul_apply]
  have hz := integral_derivative_zero p (fun X => (f X : ℂ) * τ X)
    (fun X => (realGradient N L f p X : ℂ) * τ X +
      (f X : ℂ) * torusDerivative N L τ p X) (hfc.mul hτc) ((K : ℝ) * B + C) hnorm hder
  rw [integral_add hsecond hfirst] at hz
  rw [integral_congr_ae hae]
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [add_comm] using hz

end SFLean.Full.W.NIX033
