module

public import SFLean.W.THW044.CubeTransport
public import OAI.Analysis.HardSphere.Geometry.ConfigurationPath

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW044

open SFLean.Full.Thermal.Energy

theorem cube_isCompact (c : Point) (l : ℝ) : IsCompact (cube c l) := by
  have he : cube c l = Icc c (fun q => c q + l) := by
    ext x
    simp only [cube, mem_setOf_eq, mem_Icc, Pi.le_def, forall_and]
  rw [he]
  exact isCompact_Icc

theorem cube_ae_mem (j : ℕ) (c : Point) (l : ℝ) :
    ∀ᵐ X ∂cubeLaw j c l, ∀ i, X i ∈ cube c l := by
  haveI := cube_finite c l
  apply ae_all_iff.mpr
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin j =>
    euclideanLaw.restrict (cube c l)) (i := i)).eventually
      (ae_restrict_mem (cube_isCompact c l).isClosed.measurableSet)

theorem continuous_memLp_cube_top {j : ℕ} {c : Point} {l : ℝ}
    {f : Config j → ℂ} (hf : Continuous f) : MemLp f ∞ (cubeLaw j c l) := by
  have hc := isCompact_univ_pi (fun _ : Fin j => cube_isCompact c l)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  apply memLp_top_of_bound hf.aestronglyMeasurable C
  filter_upwards [cube_ae_mem j c l] with X hX
  exact hC X (by simpa only [Set.mem_pi, mem_univ, true_implies] using hX)

theorem derivative_mul {j : ℕ} {f g : Config j → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (p : Direction j) :
    derivative j (f * g) p = f * derivative j g p + derivative j f p * g := by
  funext X
  unfold derivative
  rw [fderiv_mul (hf.differentiable (by norm_num) X) (hg.differentiable (by norm_num) X)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    Pi.mul_apply, Pi.add_apply, smul_eq_mul]
  ring

def cubeMultiplier {j : ℕ} {c : Point} {l : ℝ} (f : Config j → ℂ)
    (hf : ContDiff ℝ 1 f) : CubeJet j c l →L[ℂ] CubeJet j c l :=
  let A := OAI.L2Multiplier.clm f (continuous_memLp_cube_top hf.continuous)
  (A.comp (.fst ℂ _ _)).prod (.pi fun p =>
    A.comp ((ContinuousLinearMap.proj p).comp (.snd ℂ _ _)) +
      (OAI.L2Multiplier.clm (derivative j f p)
        (continuous_memLp_cube_top (derivative_continuous hf p))).comp (.fst ℂ _ _))

theorem cubeMultiplier_smooth {j : ℕ} {c : Point} {l : ℝ}
    {f g : Config j → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgm : MemLp g 2 (cubeLaw j c l))
    (hgd : ∀ p, MemLp (derivative j g p) 2 (cubeLaw j c l)) :
    ∃ hfg : MemLp (f * g) 2 (cubeLaw j c l),
    ∃ hfgd : ∀ p, MemLp (derivative j (f * g) p) 2 (cubeLaw j c l),
      cubeMultiplier f hf (hgm.toLp g, fun p => (hgd p).toLp (derivative j g p)) =
        (hfg.toLp (f * g), fun p => (hfgd p).toLp (derivative j (f * g) p)) := by
  let hfm := continuous_memLp_cube_top (c := c) (l := l) hf.continuous
  let hfd := fun p => continuous_memLp_cube_top (c := c) (l := l) (derivative_continuous hf p)
  have hfg : MemLp (f * g) 2 (cubeLaw j c l) := hfm.mul hgm
  have hfgd (p) : MemLp (derivative j (f * g) p) 2 (cubeLaw j c l) := by
    rw [derivative_mul hf hg]
    exact (hfm.mul (hgd p)).add ((hfd p).mul hgm)
  refine ⟨hfg, hfgd, ?_⟩
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm f hfm (hgm.toLp g),
      hgm.coeFn_toLp, hfg.coeFn_toLp] with X h1 h2 h3
    change (OAI.L2Multiplier.clm f hfm (hgm.toLp g)) X = (hfg.toLp (f * g)) X
    rw [h1, h2, h3]
    rfl
  · funext p
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm f hfm ((hgd p).toLp (derivative j g p)),
      OAI.L2Multiplier.coe_clm (derivative j f p) (hfd p) (hgm.toLp g),
      Lp.coeFn_add (OAI.L2Multiplier.clm f hfm ((hgd p).toLp (derivative j g p)))
        (OAI.L2Multiplier.clm (derivative j f p) (hfd p) (hgm.toLp g)),
      hgm.coeFn_toLp, (hgd p).coeFn_toLp, (hfgd p).coeFn_toLp] with X h1 h2 h3 h4 h5 h6
    change (OAI.L2Multiplier.clm f hfm ((hgd p).toLp (derivative j g p)) +
      OAI.L2Multiplier.clm (derivative j f p) (hfd p) (hgm.toLp g)) X =
        ((hfgd p).toLp (derivative j (f * g) p)) X
    rw [h3, Pi.add_apply, h1, h2, h4, h5, h6, derivative_mul hf hg]
    rfl

theorem cube_multiplier_bound {j : ℕ} {c : Point} {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) {f : Config j → ℂ} (hf : ContDiff ℝ 1 f)
    (hz : ∀ X i k, i ≠ k → distance (.container univ) (X i) (X k) ≤ a → f X = 0)
    (u : CubeJet j c l) (hu : u ∈ cubeH1 j c l) :
    cubeConstant * a / l ^ 3 * (j : ℝ) * ((j : ℝ) - 1) *
        ‖(cubeMultiplier f hf u).1‖ ^ 2 ≤
      ∑ p : Direction j, ‖(cubeMultiplier f hf u).2 p‖ ^ 2 := by
  have hc : IsClosed {v : CubeJet j c l |
      cubeConstant * a / l ^ 3 * (j : ℝ) * ((j : ℝ) - 1) * ‖v.1‖ ^ 2 ≤
        ∑ p : Direction j, ‖v.2 p‖ ^ 2} :=
    isClosed_le (continuous_const.mul (continuous_fst.norm.pow 2))
      (continuous_finsetSum _ (fun p _ => ((continuous_apply p).comp continuous_snd).norm.pow 2))
  apply (hc.preimage (cubeMultiplier f hf).continuous).closure_subset_iff.mpr ?_ hu
  rintro _ ⟨g, hg, hgm, hgd, rfl⟩
  obtain ⟨hfg, hfgd, he⟩ := cubeMultiplier_smooth hf (hg.of_le (by simp)) hgm hgd
  change cubeConstant * a / l ^ 3 * (j : ℝ) * ((j : ℝ) - 1) *
      ‖(cubeMultiplier f hf (hgm.toLp g, fun p => (hgd p).toLp (derivative j g p))).1‖ ^ 2 ≤
    ∑ p : Direction j,
      ‖(cubeMultiplier f hf (hgm.toLp g, fun p => (hgd p).toLp (derivative j g p))).2 p‖ ^ 2
  rw [he]
  exact smooth_cube_bound hl ha (hf.mul (hg.of_le (by simp))) hfg hfgd (by
    intro X i k hik hdist
    simp [Pi.mul_apply, hz X i k hik hdist])

theorem cubeMultiplier_scalar_ae {j : ℕ} {c : Point} {l : ℝ}
    (f : Config j → ℂ) (hf : ContDiff ℝ 1 f) (u : CubeJet j c l) :
    (cubeMultiplier f hf u).1 =ᵐ[cubeLaw j c l] fun X => f X * u.1 X :=
  OAI.L2Multiplier.coe_clm f (continuous_memLp_cube_top hf.continuous) u.1

theorem cubeMultiplier_gradient_ae {j : ℕ} {c : Point} {l : ℝ}
    (f : Config j → ℂ) (hf : ContDiff ℝ 1 f) (u : CubeJet j c l) (p : Direction j) :
    (cubeMultiplier f hf u).2 p =ᵐ[cubeLaw j c l]
      fun X => f X * u.2 p X + derivative j f p X * u.1 X := by
  let A := OAI.L2Multiplier.clm f (continuous_memLp_cube_top (c := c) (l := l) hf.continuous)
  let B := OAI.L2Multiplier.clm (derivative j f p)
    (continuous_memLp_cube_top (c := c) (l := l) (derivative_continuous hf p))
  filter_upwards [Lp.coeFn_add (A (u.2 p)) (B u.1),
    OAI.L2Multiplier.coe_clm f (continuous_memLp_cube_top hf.continuous) (u.2 p),
    OAI.L2Multiplier.coe_clm (derivative j f p)
      (continuous_memLp_cube_top (derivative_continuous hf p)) u.1] with X h1 h2 h3
  change (A (u.2 p) + B u.1) X = _
  rw [h1, Pi.add_apply, h2, h3]

end SFLean.Full.W.THW044
