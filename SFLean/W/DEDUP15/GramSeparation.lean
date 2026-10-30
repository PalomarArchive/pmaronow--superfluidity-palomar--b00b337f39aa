module

public import SFLean.Full.Contrib.AFD25.KernelStatements
public import SFLean.W.THW008.Coordinates
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP15
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.AFD25

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

theorem gramRows_summable (v : ℕ → Lp ℂ 2 μ)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) :
    ∀ᵐ X ∂μ, Summable (fun k => ‖star (v k X) • v k‖) := by
  let f : ℕ → Lp ℂ 2 μ := fun k => (‖v k‖ : ℂ) • v k
  have hs : Summable (fun k => ‖f k‖) := by
    simpa only [f, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), pow_two] using hv
  have ha := summable_norm_of_tsum_eLpNorm_ne_top (μ := μ) (p := 2) (by norm_num)
    (f := fun k => (f k : A → ℂ))
    (by simpa only [← Lp.enorm_def] using
      (tsum_enorm_ne_top_iff_summable_norm.mpr hs))
  have hc := ae_all_iff.mpr (fun k => Lp.coeFn_smul (‖v k‖ : ℂ) (v k))
  filter_upwards [ha, hc] with X hX hc
  convert hX using 1
  ext k
  rw [hc k]
  simp only [norm_smul, norm_star, Pi.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_comm]

def gramAction (v : ℕ → Lp ℂ 2 μ) (z : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ∑' k, inner ℂ (v k) z • v k

theorem gramAction_summable (v : ℕ → Lp ℂ 2 μ)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) (z : Lp ℂ 2 μ) :
    Summable (fun k => ‖inner ℂ (v k) z • v k‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (f := fun k => ‖v k‖ ^ 2 * ‖z‖)
    _ (hv.mul_right _)
  intro k
  rw [norm_smul]
  calc
    _ ≤ (‖v k‖ * ‖z‖) * ‖v k‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = _ := by ring

theorem gramAction_pair (v : ℕ → Lp ℂ 2 μ)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) (u z : Lp ℂ 2 μ) :
    inner ℂ u (gramAction v z) =
      ∑' k, inner ℂ u (v k) * inner ℂ (v k) z := by
  have h := (Summable.of_norm (gramAction_summable v hv z)).hasSum.mapL (innerSL ℂ u)
  simpa only [gramAction, innerSL_apply_apply, inner_smul_right, mul_comm] using h.tsum_eq.symm

theorem gramAction_coe (v : ℕ → Lp ℂ 2 μ)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) (z : Lp ℂ 2 μ) :
    ∀ᵐ X ∂μ, gramAction v z X = ∑' k, v k X * inner ℂ (v k) z := by
  have hs := Lp.coeFn_tsum
    (tsum_enorm_ne_top_iff_summable_norm.mpr (gramAction_summable v hv z))
  have hc := ae_all_iff.mpr (fun k => Lp.coeFn_smul (inner ℂ (v k) z) (v k))
  filter_upwards [hs, hc] with X hX hc
  exact hX.trans (tsum_congr (fun k => by
    rw [hc k]; simp only [Pi.smul_apply, smul_eq_mul, mul_comm]))

def gramRow (v : ℕ → Lp ℂ 2 μ) (X : A) : Lp ℂ 2 μ :=
  ∑' k, star (v k X) • v k

theorem gramRow_pair (v : ℕ → Lp ℂ 2 μ) {X : A}
    (hX : Summable (fun k => ‖star (v k X) • v k‖)) (z : Lp ℂ 2 μ) :
    inner ℂ (gramRow v X) z = ∑' k, v k X * inner ℂ (v k) z := by
  have h := (Summable.of_norm hX).hasSum.mapL (innerSLFlip ℂ z)
  simpa only [gramRow, innerSLFlip_apply_apply, inner_smul_left,
    starRingEnd_apply, star_star] using h.tsum_eq.symm

theorem gramRow_coe (v : ℕ → Lp ℂ 2 μ) {X : A}
    (hX : Summable (fun k => ‖star (v k X) • v k‖)) :
    ∀ᵐ Y ∂μ, gramRow v X Y = star (∑' k, v k X * star (v k Y)) := by
  have hs := Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hX)
  have hc := ae_all_iff.mpr (fun k => Lp.coeFn_smul (star (v k X)) (v k))
  filter_upwards [hs, hc] with Y hY hc
  change _ = starRingEnd ℂ (∑' k, v k X * star (v k Y))
  rw [Complex.conj_tsum]
  exact hY.trans (tsum_congr (fun k => by
    rw [hc k]; simp only [Pi.smul_apply, smul_eq_mul, starRingEnd_apply, star_mul, star_star,
      mul_comm]))

theorem GramKernelSeparationStatement_holds : GramKernelSeparationStatement := by
  intro g j v w hv hw he
  have := THW008.configLaw_sigmaFinite g j
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have ha (z : Scalar g j) : gramAction v z = gramAction w z := by
    apply ext_inner_left ℂ
    intro u
    rw [gramAction_pair v hv.summable, gramAction_pair w hw.summable, he]
  have hc := ae_all_iff.mpr (fun n =>
    (gramAction_coe v hv.summable (TopologicalSpace.denseSeq (Scalar g j) n)).and
      (gramAction_coe w hw.summable (TopologicalSpace.denseSeq (Scalar g j) n)))
  filter_upwards [gramRows_summable v hv.summable, gramRows_summable w hw.summable, hc]
    with X hvX hwX hc
  have hr : gramRow v X = gramRow w X := by
    apply ext_inner_right ℂ
    intro z
    apply (TopologicalSpace.denseRange_denseSeq (Scalar g j)).induction_on
      (p := fun z => inner ℂ (gramRow v X) z = inner ℂ (gramRow w X) z) z
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
    intro n
    rw [gramRow_pair v hvX, gramRow_pair w hwX, ← (hc n).1, ← (hc n).2, ha]
  filter_upwards [gramRow_coe v hvX, gramRow_coe w hwX] with Y hvY hwY
  apply star_injective
  exact hvY.symm.trans ((congrArg (fun u : Scalar g j => u Y) hr).trans hwY)

end SFLean.Full.W.DEDUP15
