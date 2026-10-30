module

public import SFLean.W.HFKA05.EnergyTransfer
public import SFLean.W.HFKA.Weights
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA05

open SFLean.Full.Contrib.HFKA05

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Strong continuity at zero along any eventually nonnegative time parameter. -/
theorem evolution_tendsto_of_nonneg {P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP : HeatEvolutionStatement P M) {A : Type} {l : Filter A} {r : A → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hn : ∀ᶠ a in l, 0 ≤ r a) (u : H) :
    Tendsto (fun a => P (r a) u) l (𝓝 u) := by
  have h := ((hP.2.2.1 u).continuousAt.tendsto).comp hr
  have h' : Tendsto (fun a => P (max 0 (r a)) u) l (𝓝 u) := by
    simpa only [max_self, hP.1, one_apply_eq_self, Function.comp_def] using h
  apply h'.congr'
  filter_upwards [hn] with a ha
  rw [max_eq_right ha]

/-- A contraction family with strong continuity also accepts a convergent vector. -/
theorem contractive_apply_tendsto {P : ℝ → H →L[ℂ] H}
    (hP : HeatEvolutionStatement P 0) {A : Type} {l : Filter A} {r : A → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hn : ∀ᶠ a in l, 0 ≤ r a)
    {v : A → H} {u : H} (hv : Tendsto v l (𝓝 u)) :
    Tendsto (fun a => P (r a) (v a)) l (𝓝 u) := by
  have hp := evolution_tendsto_of_nonneg hP hr hn u
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  have hlim : Tendsto (fun a => ‖v a - u‖ + ‖P (r a) u - u‖) l (𝓝 0) := by
    simpa using (hv.sub (tendsto_const_nhds (x := u))).norm.add
      (hp.sub (tendsto_const_nhds (x := u))).norm
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hn] with a ha
  calc
    ‖P (r a) (v a) - u‖ ≤ ‖P (r a) (v a) - P (r a) u‖ + ‖P (r a) u - u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖P (r a) (v a - u)‖ + ‖P (r a) u - u‖ := by rw [map_sub]
    _ ≤ ‖v a - u‖ + ‖P (r a) u - u‖ := by
      have hb := hP.2.2.2.2 (r a) ha (v a - u)
      simpa using add_le_add_right hb ‖P (r a) u - u‖

/-- The normalized time variable keeps the integration law fixed as t tends to zero. -/
def duhamelAverage (P₀ P : ℝ → H →L[ℂ] H) (B : H →L[ℂ] H)
    (g : H) (t : ℝ) (s : Defs.Paths.Time) : H :=
  P₀ (t * (1-s.val)) (B (P (t*s.val) g))

theorem duhamelAverage_tendsto {P₀ P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP₀ : HeatEvolutionStatement P₀ 0) (hP : HeatEvolutionStatement P M)
    (B : H →L[ℂ] H) (g : H) (s : Defs.Paths.Time) :
    Tendsto (fun t => duhamelAverage P₀ P B g t s) (𝓝[>] 0) (𝓝 (B g)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hleft : Tendsto (fun t : ℝ => t * (1-s.val)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const (1-s.val)
  have hright : Tendsto (fun t : ℝ => t * s.val) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const s.val
  have hnleft : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t * (1-s.val) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (le_of_lt ht) (sub_nonneg.mpr s.property.2)
  have hnright : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t * s.val := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (le_of_lt ht) s.property.1
  exact contractive_apply_tendsto hP₀ hleft hnleft
    (B.continuous.continuousAt.tendsto.comp
      (evolution_tendsto_of_nonneg hP hright hnright g))

theorem duhamelAverage_norm_le {P₀ P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP₀ : HeatEvolutionStatement P₀ 0) (hP : HeatEvolutionStatement P M)
    (hM : 0 ≤ M) (B : H →L[ℂ] H) (g : H) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (s : Defs.Paths.Time) : ‖duhamelAverage P₀ P B g t s‖ ≤ ‖B‖ * Real.exp M * ‖g‖ := by
  have hleft : 0 ≤ t * (1-s.val) := mul_nonneg ht.le (sub_nonneg.mpr s.property.2)
  have hright : 0 ≤ t * s.val := mul_nonneg ht.le s.property.1
  have htime : t * s.val ≤ 1 :=
    (mul_le_mul_of_nonneg_left s.property.2 ht.le).trans (by simpa using ht1)
  have hb₀ := hP₀.2.2.2.2 (t * (1-s.val)) hleft (B (P (t*s.val) g))
  have hb := hP.2.2.2.2 (t*s.val) hright g
  have he : Real.exp (M * (t*s.val)) ≤ Real.exp M :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc
    _ ≤ ‖B (P (t*s.val) g)‖ := by
      simpa only [duhamelAverage, zero_mul, Real.exp_zero, one_mul] using hb₀
    _ ≤ ‖B‖ * ‖P (t*s.val) g‖ := B.le_opNorm _
    _ ≤ ‖B‖ * (Real.exp (M*(t*s.val)) * ‖g‖) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ ‖B‖ * Real.exp M * ‖g‖ := by
      nlinarith [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right he (norm_nonneg g)) (norm_nonneg B)]

/-- Once a normalized Duhamel identity is identified with the concrete kernel,
the scalar first variation follows by dominated convergence on the fixed time law. -/
theorem firstVariation_of_duhamel {P₀ P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP₀ : HeatEvolutionStatement P₀ 0) (hP : HeatEvolutionStatement P M)
    (hM : 0 ≤ M) (B : H →L[ℂ] H) (g : H)
    (hi : ∀ t : ℝ, 0 < t → Integrable (duhamelAverage P₀ P B g t) Fix2.OP.timeLaw)
    (hd : ∀ t : ℝ, 0 < t → P₀ t g - P t g =
      (t : ℂ) • ∫ s, duhamelAverage P₀ P B g t s ∂Fix2.OP.timeLaw) :
    Tendsto (fun t : ℝ => t⁻¹ *
      ((inner ℂ g (P₀ t g)).re - (inner ℂ g (P t g)).re))
      (𝓝[>] 0) (𝓝 (inner ℂ g (B g)).re) := by
  let : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨SFLean.Full.W.HFKA.timeLaw_mass⟩
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).mono
      fun _ h => h.le
  have hlim : Tendsto (fun t : ℝ =>
      ∫ s, duhamelAverage P₀ P B g t s ∂Fix2.OP.timeLaw) (𝓝[>] 0) (𝓝 (B g)) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := Fix2.OP.timeLaw) (l := 𝓝[>] (0 : ℝ))
      (F := duhamelAverage P₀ P B g) (f := fun _ => B g)
      (fun _ => ‖B‖ * Real.exp M * ‖g‖)
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hi t ht).1)
      (by
        filter_upwards [self_mem_nhdsWithin, ht1] with t ht htt
        exact Eventually.of_forall (duhamelAverage_norm_le hP₀ hP hM B g t ht htt))
      (integrable_const _) (Eventually.of_forall (duhamelAverage_tendsto hP₀ hP B g))
    simpa using h
  have hcont : Continuous (fun v : H => (inner ℂ g v).re) :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  have hpair := hcont.continuousAt.tendsto.comp hlim
  apply hpair.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := congrArg (fun v : H => (inner ℂ g v).re) (hd t ht)
  simp only [inner_sub_right, Complex.sub_re, inner_smul_right, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at he
  rw [he]
  simp only [Function.comp_def]
  field_simp [ne_of_gt (show 0 < t from ht)]

end SFLean.Full.W.HFKA05
