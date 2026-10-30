module

public import SFLean.W.CFIX.Sparse.Grid
public import SFLean.W.THW044.CubeMultipliers

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology ContDiff

namespace SFLean.Full.W.CFIX
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL
open SFLean.Full.W.THW045

theorem sparse_cube_half (U : Set Point) (hU : MeasurableSet U)
    (l : ℝ) (hl : 0 < l) (v : Site) (hv : v ∉ denseCells U l) :
    cubeLaw 1 (gridBase l v) l univ / 2 ≤
      cubeLaw 1 (gridBase l v) l {X | X 0 ∉ U} := by
  let ν := euclideanLaw.restrict (cube (gridBase l v) l)
  let := SFLean.Full.W.THW044.cube_finite (gridBase l v) l
  let := SFLean.Full.W.THW044.cubeLaw_finite 1 (gridBase l v) l
  have hp : MeasurePreserving (fun X : Config 1 => X 0)
      (cubeLaw 1 (gridBase l v) l) ν := measurePreserving_piUnique _
  have hm : (cubeLaw 1 (gridBase l v) l).real univ = l^3 := by
    have he := hp.measure_preimage MeasurableSet.univ.nullMeasurableSet
    simpa only [preimage_univ, Measure.real] using
      (congrArg ENNReal.toReal he).trans (cube_mass (gridBase l v) l hl)
  have he : (cubeLaw 1 (gridBase l v) l).real {X | X 0 ∈ U} =
      (euclideanLaw (gridCell l v ∩ U)).toReal := by
    change ((cubeLaw 1 (gridBase l v) l) ((fun X : Config 1 => X 0) ⁻¹' U)).toReal = _
    rw [hp.measure_preimage hU.nullMeasurableSet]
    have hr := congrArg (fun μ : Measure Point => μ U) (gridCell_restrict l v)
    rw [Measure.restrict_apply hU, Measure.restrict_apply hU] at hr
    simpa only [ν, Measure.restrict_apply hU, inter_comm] using
      (congrArg ENNReal.toReal hr).symm
  have hs : (cubeLaw 1 (gridBase l v) l).real {X | X 0 ∈ U} ≤ l^3/2 := by
    rw [he]
    exact le_of_not_gt hv
  have hzeroSet : MeasurableSet {X : Config 1 | X 0 ∈ U} :=
    hU.preimage (measurable_pi_apply 0)
  have ha := measureReal_add_measureReal_compl
    (μ := cubeLaw 1 (gridBase l v) l) hzeroSet
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  change (cubeLaw 1 (gridBase l v) l).real univ / 2 ≤ _
  rw [hm]
  change _ ≤ (cubeLaw 1 (gridBase l v) l).real {X | X 0 ∉ U}
  change (cubeLaw 1 (gridBase l v) l).real {X | X 0 ∈ U} +
    (cubeLaw 1 (gridBase l v) l).real {X | X 0 ∉ U} = _ at ha
  rw [hm] at ha
  linarith

theorem sparse_cube_smooth (hP : SparseCubePoincareStatement)
    (U : Set Point) (hU : MeasurableSet U) (l : ℝ) (hl : 0 < l)
    (v : Site) (hv : v ∉ denseCells U l) (f : Config 1 → ℂ)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ X, X 0 ∉ U → f X = 0) :
    (∫ X, ‖f X‖^2 ∂cubeLaw 1 (gridBase l v) l) ≤
      (3*l^2/Real.pi^2) *
        ∫ X, ∑ p : Direction 1, ‖derivative 1 f p X‖^2
          ∂cubeLaw 1 (gridBase l v) l := by
  let := SFLean.Full.W.THW044.cubeLaw_finite 1 (gridBase l v) l
  have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hm : MemLp f 2 (cubeLaw 1 (gridBase l v) l) :=
    (SFLean.Full.W.THW044.continuous_memLp_cube_top hf.continuous).mono_exponent (by norm_num)
  have hd : ∀ p, MemLp (derivative 1 f p) 2 (cubeLaw 1 (gridBase l v) l) := fun p =>
    (SFLean.Full.W.THW044.continuous_memLp_cube_top
      (continuous_derivative h1 p)).mono_exponent (by norm_num)
  have hjet : (hm.toLp f, fun p => (hd p).toLp (derivative 1 f p)) ∈
      cubeH1 1 (gridBase l v) l := subset_closure ⟨f, hf, hm, hd, rfl⟩
  have hE : MeasurableSet {X : Config 1 | X 0 ∉ U} :=
    (hU.preimage (measurable_pi_apply 0)).compl
  have hzero : ∀ᵐ X ∂(cubeLaw 1 (gridBase l v) l).restrict {X | X 0 ∉ U},
      hm.toLp f X = 0 := by
    filter_upwards [ae_restrict_of_ae hm.coeFn_toLp, ae_restrict_mem hE] with X hX hmem
    rw [hX, hz X hmem]
  have h := hP (gridBase l v) l hl _ hE (sparse_cube_half U hU l hl v hv) _ hjet hzero
  simp only [OAI.HardSphere.norm_sq_toLp_eq_integral] at h
  rw [integral_finsetSum _ (fun p _ => (hd p).integrable_norm_pow (by norm_num))]
  exact h

theorem sparse_cube_lintegral (hP : SparseCubePoincareStatement)
    (U : Set Point) (hU : MeasurableSet U) (l : ℝ) (hl : 0 < l)
    (v : Site) (hv : v ∉ denseCells U l) (f : Config 1 → ℂ)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ X, X 0 ∉ U → f X = 0) :
    (∫⁻ X, ENNReal.ofReal (‖f X‖^2) ∂cubeLaw 1 (gridBase l v) l) ≤
      ENNReal.ofReal (3*l^2/Real.pi^2) *
        ∫⁻ X, ENNReal.ofReal (∑ p : Direction 1, ‖derivative 1 f p X‖^2)
          ∂cubeLaw 1 (gridBase l v) l := by
  let := SFLean.Full.W.THW044.cubeLaw_finite 1 (gridBase l v) l
  have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hm : MemLp f 2 (cubeLaw 1 (gridBase l v) l) :=
    (SFLean.Full.W.THW044.continuous_memLp_cube_top hf.continuous).mono_exponent (by norm_num)
  have hd : ∀ p, MemLp (derivative 1 f p) 2 (cubeLaw 1 (gridBase l v) l) := fun p =>
    (SFLean.Full.W.THW044.continuous_memLp_cube_top
      (continuous_derivative h1 p)).mono_exponent (by norm_num)
  have hn := ofReal_integral_eq_lintegral_ofReal
    (hm.integrable_norm_pow (by norm_num))
    (Eventually.of_forall (fun X => sq_nonneg ‖f X‖))
  have hg := ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum Finset.univ (fun p _ => (hd p).integrable_norm_pow (by norm_num)))
    (Eventually.of_forall (fun X => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have h := ENNReal.ofReal_le_ofReal (sparse_cube_smooth hP U hU l hl v hv f hf hz)
  rwa [ENNReal.ofReal_mul (by positivity), hn, hg] at h

end SFLean.Full.W.CFIX
