module

public import SFLean.W.THW039.L2
public import SFLean.W.THW039.Calculus

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.THW039

open SFLean.Full.Thermal.Energy

def smoothingScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem smoothingScale_pos (n : ℕ) : 0 < smoothingScale n := by
  unfold smoothingScale
  positivity

theorem smoothingScale_tendsto : Tendsto smoothingScale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem differential_tendsto_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : E) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => OAI.HilbertRegularization.differential (e n) z) atTop
      (𝓝 (OAI.HilbertRegularization.differential 0 z)) := by
  by_cases hz : z = 0
  · have hzero (t : ℝ) : OAI.HilbertRegularization.differential t z = 0 := by
      ext w
      simp [hz, OAI.HilbertRegularization.differential]
    simpa only [hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : E →L[ℝ] ℂ)) atTop (𝓝 0))
  have hp : Real.sqrt (‖z‖ ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
    simp [Real.sqrt_sq (norm_nonneg z), hz]
  exact ((((tendsto_const_nhds (x := ‖z‖ ^ 2)).add (he.pow 2)).sqrt.inv₀ hp).smul
    tendsto_const_nhds)

theorem differential_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ε : ℝ} (hε : 0 < ε) :
    Continuous (OAI.HilbertRegularization.differential (E := E) ε) := by
  have he : OAI.HilbertRegularization.differential (E := E) ε =
      fderiv ℝ (OAI.HilbertRegularization.regularize ε) :=
    funext fun z => (OAI.HilbertRegularization.fderiv_eq hε z).symm
  rw [he]
  exact (OAI.HilbertRegularization.smooth hε).continuous_fderiv (by simp)

theorem zeroCoefficient_meas {g : Geometry} {j : ℕ} (u : Scalar g j) :
    AEStronglyMeasurable (fun X => OAI.HilbertRegularization.differential 0
      (valueBundleCLM g j u X)) (configLaw g j) := by
  apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun n X =>
    OAI.HilbertRegularization.differential (smoothingScale n) (valueBundleCLM g j u X))
  · intro n
    exact (differential_continuous (smoothingScale_pos n)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)
  · exact Eventually.of_forall fun X => differential_tendsto_zero _ smoothingScale_tendsto

def regularScalar {g : Geometry} {j : ℕ} (u : Scalar g j) {ε : ℝ} (hε : 0 < ε) : Scalar g j :=
  rmsScale j • (OAI.HilbertRegularization.lipschitz hε).compLp
    (OAI.HilbertRegularization.zero hε.le) (valueBundleCLM g j u)

def regularPartial {g : Geometry} {j : ℕ} (u : Jet g j) {ε : ℝ} (hε : 0 < ε)
    (p : Direction j) : Scalar g j :=
  rmsScale j • OAI.L2Contraction.fieldApply
    (fun X => OAI.HilbertRegularization.differential ε (valueBundleCLM g j u.1 X))
    ((differential_continuous hε).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
    (Eventually.of_forall fun X => OAI.HilbertRegularization.differential_le _ _)
    (gradientBundleCLM g j p u)

def regularJet {g : Geometry} {j : ℕ} (u : Jet g j) {ε : ℝ} (hε : 0 < ε) : Jet g j :=
  (regularScalar u.1 hε, fun p => regularPartial u hε p)

def rmsPartial {g : Geometry} {j : ℕ} (u : Jet g j) (p : Direction j) : Scalar g j :=
  rmsScale j • OAI.L2Contraction.fieldApply
    (fun X => OAI.HilbertRegularization.differential 0 (valueBundleCLM g j u.1 X))
    (zeroCoefficient_meas u.1)
    (Eventually.of_forall fun X => OAI.HilbertRegularization.differential_le _ _)
    (gradientBundleCLM g j p u)

def rmsJet {g : Geometry} {j : ℕ} (u : Jet g j) : Jet g j :=
  (rmsScalar u.1, fun p => rmsPartial u p)

theorem norm_rmsPartial_le {g : Geometry} {j : ℕ} (u : Jet g j) (p : Direction j) :
    ‖rmsPartial u p‖ ≤ rmsScale j * ‖gradientBundleCLM g j p u‖ := by
  rw [rmsPartial, norm_smul, Real.norm_eq_abs, abs_of_pos (rmsScale_pos j)]
  exact mul_le_mul_of_nonneg_left (OAI.L2Contraction.norm_fieldApply_le _ _ _ _)
    (rmsScale_pos j).le

theorem kinetic_rmsJet_le {g : Geometry} {j : ℕ} (u : Jet g j) :
    kinetic (rmsJet u) ≤ kinetic u := by
  have hp (p : Direction j) : ‖rmsPartial u p‖ ^ 2 ≤
      rmsScale j ^ 2 * ‖gradientBundleCLM g j p u‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_rmsPartial_le u p) 2
  have hh := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hp p)
  rw [← Finset.mul_sum, sum_norm_gradientBundleCLM_sq, rmsScale_sq] at hh
  have hfac : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  simpa only [← mul_assoc, inv_mul_cancel₀ hfac, one_mul, kinetic, rmsJet] using hh

theorem compLp_eq_toLp {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {c : ℝ≥0} {f : E → F}
    (hf : LipschitzWith c f) (h0 : f 0 = 0) (u : Lp E 2 μ) :
    hf.compLp h0 u = (hf.comp_memLp h0 (Lp.memLp u)).toLp (f ∘ u) := by
  apply Lp.ext
  exact (hf.coeFn_compLp h0 u).trans (MemLp.coeFn_toLp _).symm

theorem normCast_lipschitz {E : Type*} [NormedAddCommGroup E] :
    LipschitzWith 1 (fun z : E => (‖z‖ : ℂ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    NNReal.coe_one, one_mul] using dist_norm_norm_le z w

theorem regularScalar_tendsto {g : Geometry} {j : ℕ} (u : Scalar g j) :
    Tendsto (fun n => regularScalar u (smoothingScale_pos n)) atTop (𝓝 (rmsScalar u)) := by
  let v := valueBundleCLM g j u
  have hg := normCast_lipschitz.comp_memLp (by simp) (Lp.memLp v)
  have hl := dominated_toLp_tendsto
    (fun n => (OAI.HilbertRegularization.lipschitz (smoothingScale_pos n)).comp_memLp
      (OAI.HilbertRegularization.zero (smoothingScale_pos n).le) (Lp.memLp v))
    hg (Lp.memLp v)
    (fun n => Eventually.of_forall fun X =>
      OAI.HilbertRegularization.norm_le (smoothingScale_pos n) (v X))
    (Eventually.of_forall fun X =>
      OAI.HilbertRegularization.tendsto_regularize (v X) smoothingScale_tendsto)
  have he : rmsScale j • hg.toLp ((fun z => (‖z‖ : ℂ)) ∘ v) = rmsScalar u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (rmsScale j) (hg.toLp _), hg.coeFn_toLp,
      coe_rmsScalar u, coe_valueBundleCLM u] with X h1 h2 h3 h4
    rw [h1]
    change rmsScale j • hg.toLp _ X = _
    rw [h2, h3]
    change rmsScale j • (‖valueBundleCLM g j u X‖ : ℂ) = _
    rw [h4]
    simp [rmsValue, Complex.real_smul]
  have hl' := hl.const_smul (rmsScale j)
  rw [he] at hl'
  simpa only [regularScalar, compLp_eq_toLp] using hl'

theorem regularPartial_tendsto {g : Geometry} {j : ℕ} (u : Jet g j) (p : Direction j) :
    Tendsto (fun n => regularPartial u (smoothingScale_pos n) p) atTop (𝓝 (rmsPartial u p)) := by
  have hl : Tendsto (fun n => OAI.L2Contraction.fieldApply
      (fun X => OAI.HilbertRegularization.differential (smoothingScale n) (valueBundleCLM g j u.1 X))
      ((differential_continuous (smoothingScale_pos n)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun X => OAI.HilbertRegularization.differential_le _ _)
      (gradientBundleCLM g j p u)) atTop
      (𝓝 (OAI.L2Contraction.fieldApply
        (fun X => OAI.HilbertRegularization.differential 0 (valueBundleCLM g j u.1 X))
        (zeroCoefficient_meas u.1)
        (Eventually.of_forall fun X => OAI.HilbertRegularization.differential_le _ _)
        (gradientBundleCLM g j p u))) := by
    apply dominated_toLp_tendsto _ _ (Lp.memLp (gradientBundleCLM g j p u))
    · intro n
      exact Eventually.of_forall fun X => OAI.HilbertRegularization.differential_apply_le _ _ _
    · exact Eventually.of_forall fun X =>
        ((ContinuousLinearMap.apply ℝ ℂ (gradientBundleCLM g j p u X)).continuous.tendsto _).comp
          (differential_tendsto_zero _ smoothingScale_tendsto)
  exact hl.const_smul (rmsScale j)

theorem regularJet_tendsto {g : Geometry} {j : ℕ} (u : Jet g j) :
    Tendsto (fun n => regularJet u (smoothingScale_pos n)) atTop (𝓝 (rmsJet u)) :=
  (regularScalar_tendsto u.1).prodMk_nhds (tendsto_pi_nhds.mpr fun p => regularPartial_tendsto u p)

end SFLean.Full.W.THW039
