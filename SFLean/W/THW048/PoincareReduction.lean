module

public import SFLean.Full.Thermal.Energy.Kinetic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW048

open SFLean.Full.Thermal.Energy

theorem l2_norm_sq_integral {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq (F := Lp ℂ 2 μ), L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem sparse_l2_bound {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] (E : Set A)
    (hhalf : μ univ / 2 ≤ μ E) (f : Lp ℂ 2 μ) (z : ℂ)
    (hzero : ∀ᵐ x ∂μ.restrict E, f x = 0)
    (horth : inner ℂ (f - Lp.const 2 μ z) (Lp.const 2 μ z) = 0) :
    ‖f‖ ^ 2 ≤ 3 * ‖f - Lp.const 2 μ z‖ ^ 2 := by
  let v := f - Lp.const 2 μ z
  have hi : Integrable (fun x => ‖v x‖ ^ 2) μ :=
    (Lp.memLp v).integrable_norm_pow (by norm_num)
  have hmass : μ.real univ ≤ 2 * μ.real E := by
    have h := ENNReal.toReal_mono (measure_ne_top μ E) hhalf
    norm_num [ENNReal.toReal_div, measureReal_def] at h ⊢
    linarith
  have hlocal : μ.real E * ‖z‖ ^ 2 = ∫ x in E, ‖v x‖ ^ 2 ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply integral_congr_ae
    filter_upwards [hzero, ae_restrict_of_ae (Lp.coeFn_sub f (Lp.const 2 μ z)),
      ae_restrict_of_ae (Lp.coeFn_const 2 μ z)] with x hx hs hc
    change ‖z‖ ^ 2 = ‖(f - Lp.const 2 μ z) x‖ ^ 2
    rw [hs]
    change ‖z‖ ^ 2 = ‖f x - (Lp.const 2 μ z) x‖ ^ 2
    rw [hx, hc]
    simp
  have hlocal_le : μ.real E * ‖z‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [hlocal, l2_norm_sq_integral]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  have hc : ‖Lp.const 2 μ z‖ ^ 2 = μ.real univ * ‖z‖ ^ 2 := by
    rw [Lp.norm_const' 2 μ z (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm]
  have hs : ‖f‖ ^ 2 = ‖v‖ ^ 2 + ‖Lp.const 2 μ z‖ ^ 2 := by
    simpa only [v, sub_add_cancel, pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (f - Lp.const 2 μ z) (Lp.const 2 μ z) horth
  have hmean : μ.real univ * ‖z‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    calc
      μ.real univ * ‖z‖ ^ 2 ≤ (2 * μ.real E) * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
      _ ≤ 2 * ‖v‖ ^ 2 := by linarith
  rw [hs, hc]
  linarith

def constantProjection {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Submodule.span ℂ {Lp.const 2 μ (1 : ℂ)}).starProjection

theorem constantProjection_exists {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) :
    ∃ z : ℂ, constantProjection μ f = Lp.const 2 μ z ∧
      inner ℂ (f - Lp.const 2 μ z) (Lp.const 2 μ z) = 0 := by
  let K := Submodule.span ℂ {Lp.const 2 μ (1 : ℂ)}
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (K.starProjection_apply_mem f)
  have hconst : z • Lp.const 2 μ (1 : ℂ) = Lp.const 2 μ z := by
    simpa using ((Lp.constₗ 2 μ ℂ).map_smul z (1 : ℂ)).symm
  have heq : constantProjection μ f = Lp.const 2 μ z := hz.symm.trans hconst
  refine ⟨z, heq, ?_⟩
  rw [← heq]
  have ho := K.starProjection_inner_eq_zero f (K.starProjection f)
    (K.starProjection_apply_mem f)
  exact ho

theorem sparse_l2_projection_bound {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] (E : Set A) (hhalf : μ univ / 2 ≤ μ E)
    (f : Lp ℂ 2 μ) (hzero : ∀ᵐ x ∂μ.restrict E, f x = 0) :
    ‖f‖ ^ 2 ≤ 3 * ‖f - constantProjection μ f‖ ^ 2 := by
  obtain ⟨z, hz, ho⟩ := constantProjection_exists μ f
  rw [hz]
  exact sparse_l2_bound μ E hhalf f z hzero ho

theorem cube_centered_bound_of_smooth (c : Point) (l C : ℝ)
    (P : CubeScalar 1 c l →L[ℂ] CubeScalar 1 c l)
    (h : ∀ f : Config 1 → ℂ,
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f →
      ∀ hf : MemLp f 2 (cubeLaw 1 c l),
      ∀ hd : ∀ p, MemLp (SFLean.Full.Thermal.Energy.derivative 1 f p) 2
        (cubeLaw 1 c l),
      ‖hf.toLp f - P (hf.toLp f)‖ ^ 2 ≤
        C * ∑ p : Direction 1,
          ‖(hd p).toLp (SFLean.Full.Thermal.Energy.derivative 1 f p)‖ ^ 2)
    (u : CubeJet 1 c l) (hu : u ∈ cubeH1 1 c l) :
    ‖u.1 - P u.1‖ ^ 2 ≤ C * ∑ p : Direction 1, ‖u.2 p‖ ^ 2 := by
  have hc : IsClosed {u : CubeJet 1 c l |
      ‖u.1 - P u.1‖ ^ 2 ≤ C * ∑ p : Direction 1, ‖u.2 p‖ ^ 2} := by
    apply isClosed_le
    · exact (continuous_fst.sub (P.continuous.comp continuous_fst)).norm.pow 2
    · exact continuous_const.mul
        (continuous_finsetSum _ (fun p _ =>
          ((continuous_apply p).comp continuous_snd).norm.pow 2))
  apply hc.closure_subset_iff.mpr ?_ hu
  rintro _ ⟨f, hf, hLp, hd, rfl⟩
  exact h f hf hLp hd

theorem cube_law_mass (c : Point) (l : ℝ) :
    cubeLaw 1 c l univ = ENNReal.ofReal l ^ 3 := by
  have hreal : realLaw = (MeasureTheory.volume : Measure ℝ) :=
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume
  have hcube : cube c l = Set.pi univ (fun a => Icc (c a) (c a + l)) := by
    ext x
    simp only [cube, mem_ofPred_eq, mem_pi, mem_univ, forall_true_left, mem_Icc]
  simp only [cubeLaw, euclideanLaw, hreal, Measure.pi_univ, Measure.restrict_apply_univ,
    Finset.prod_const]
  rw [hcube, Measure.pi_pi]
  simp

theorem cube_law_finite (c : Point) (l : ℝ) : IsFiniteMeasure (cubeLaw 1 c l) := by
  constructor
  rw [cube_law_mass]
  finiteness

def cubeProjection (c : Point) (l : ℝ) :
    CubeScalar 1 c l →L[ℂ] CubeScalar 1 c l := by
  let := cube_law_finite c l
  exact constantProjection (cubeLaw 1 c l)

theorem sparseCubePoincare_of_smooth
    (h : ∀ c l, 0 < l → ∀ f : Config 1 → ℂ,
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f →
      ∀ hf : MemLp f 2 (cubeLaw 1 c l),
      ∀ hd : ∀ p, MemLp (SFLean.Full.Thermal.Energy.derivative 1 f p) 2
        (cubeLaw 1 c l),
      ‖hf.toLp f - cubeProjection c l (hf.toLp f)‖ ^ 2 ≤
        l ^ 2 / Real.pi ^ 2 * ∑ p : Direction 1,
          ‖(hd p).toLp (SFLean.Full.Thermal.Energy.derivative 1 f p)‖ ^ 2) :
    SparseCubePoincareStatement := by
  intro c l hl E _ hhalf u hu hzero
  let := cube_law_finite c l
  have hnorm := sparse_l2_projection_bound (cubeLaw 1 c l) E hhalf u.1 hzero
  have hcenter := cube_centered_bound_of_smooth c l (l ^ 2 / Real.pi ^ 2)
    (cubeProjection c l) (h c l hl) u hu
  change ‖u.1‖ ^ 2 ≤ 3 * ‖u.1 - cubeProjection c l u.1‖ ^ 2 at hnorm
  calc
    ‖u.1‖ ^ 2 ≤ 3 * ‖u.1 - cubeProjection c l u.1‖ ^ 2 := hnorm
    _ ≤ 3 * (l ^ 2 / Real.pi ^ 2 * ∑ p : Direction 1, ‖u.2 p‖ ^ 2) := by
      linarith
    _ = 3 * l ^ 2 / Real.pi ^ 2 * ∑ p : Direction 1, ‖u.2 p‖ ^ 2 := by ring

end SFLean.Full.W.THW048
