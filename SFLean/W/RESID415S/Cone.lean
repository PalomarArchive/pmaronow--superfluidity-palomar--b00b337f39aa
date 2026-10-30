module

public import SFLean.Full.Contrib.RESID415S.Maximum
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID415S
open SFLean.Full.Contrib.RESID415S

lemma nonnegative_closed : IsClosed {z : ℂ | Nonnegative z} :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)

lemma nonnegative_zero : Nonnegative (0 : ℂ) := by
  simp [Nonnegative]

lemma nonnegative_mul {z w : ℂ} (hz : Nonnegative z) (hw : Nonnegative w) :
    Nonnegative (z * w) := by
  simp only [Nonnegative, Complex.mul_im, Complex.mul_re, hz.1, hw.1,
    mul_zero, zero_mul, add_zero, sub_zero]
  exact ⟨trivial, mul_nonneg hz.2 hw.2⟩

lemma nonnegative_ofReal {a : ℝ} (ha : 0 ≤ a) : Nonnegative (a : ℂ) :=
  ⟨Complex.ofReal_im a, ha⟩

lemma nonnegative_star {z : ℂ} (hz : Nonnegative z) : Nonnegative (star z) := by
  simpa [Nonnegative, hz.1] using hz

lemma nonnegative_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hi : Integrable f μ) (hf : ∀ᵐ x ∂μ, Nonnegative (f x)) :
    Nonnegative (∫ x, f x ∂μ) := by
  constructor
  · change RCLike.im (∫ x, f x ∂μ) = 0
    rw [← integral_im hi]
    exact integral_eq_zero_of_ae (hf.mono fun _ h => h.1)
  · change 0 ≤ RCLike.re (∫ x, f x ∂μ)
    rw [← integral_re hi]
    exact integral_nonneg_of_ae (hf.mono fun _ h => h.2)

lemma nonnegative_inner {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u w : Lp ℂ 2 μ}
    (hu : ∀ᵐ x ∂μ, Nonnegative (u x)) (hw : ∀ᵐ x ∂μ, Nonnegative (w x)) :
    Nonnegative (inner ℂ u w) := by
  rw [L2.inner_def]
  apply nonnegative_integral (L2.integrable_inner u w)
  filter_upwards [hu, hw] with x hx hy
  simpa only [RCLike.inner_apply, starRingEnd_apply, mul_comm] using
    nonnegative_mul (nonnegative_star hx) hy

lemma nonnegative_Lp_closed {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsClosed {u : Lp ℂ 2 μ | ∀ᵐ x ∂μ, Nonnegative (u x)} := by
  apply IsSeqClosed.isClosed
  intro f f₀ hf ht
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hf, hφ] with x hx ht
  exact nonnegative_closed.mem_of_tendsto ht (Eventually.of_forall fun n => hx (φ n))

lemma nonnegative_indicator {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    ∀ᵐ x ∂μ, Nonnegative ((indicatorConstLp 2 hs hμs (1 : ℂ)) x) := by
  filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
    (hs := hs) (hμs := hμs) (c := (1 : ℂ))] with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h, Nonnegative]

lemma nonnegative_of_setIntegrals {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {f : X → ℂ}
    (hi : ∀ s, MeasurableSet s → μ s < ⊤ → IntegrableOn f s μ)
    (hp : ∀ s, MeasurableSet s → μ s < ⊤ → Nonnegative (∫ x in s, f x ∂μ)) :
    ∀ᵐ x ∂μ, Nonnegative (f x) := by
  have him : (fun x => (f x).im) =ᵐ[μ] 0 :=
    ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s hs hμs => (hi s hs hμs).im)
      (fun s hs hμs => by
        change ∫ x in s, RCLike.im (f x) ∂μ = 0
        rw [integral_im (hi s hs hμs)]
        exact (hp s hs hμs).1)
  have hre : 0 ≤ᵐ[μ] fun x => (f x).re :=
    ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun s hs hμs => (hi s hs hμs).re)
      (fun s hs hμs => by
        change 0 ≤ ∫ x in s, RCLike.re (f x) ∂μ
        rw [integral_re (hi s hs hμs)]
        exact (hp s hs hμs).2)
  filter_upwards [him, hre] with x hx hy
  exact ⟨hx, hy⟩

lemma nonnegative_of_inner_tests {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] (f : Lp ℂ 2 μ)
    (hp : ∀ u : Lp ℂ 2 μ, (∀ᵐ x ∂μ, Nonnegative (u x)) →
      Nonnegative (inner ℂ u f)) :
    ∀ᵐ x ∂μ, Nonnegative (f x) := by
  apply nonnegative_of_setIntegrals
    (fun s _ hμs => integrableOn_Lp_of_measure_ne_top f (by norm_num) hμs.ne)
  intro s hs hμs
  rw [← L2.inner_indicatorConstLp_one hs hμs.ne f]
  exact hp _ (nonnegative_indicator hs hμs.ne)

end SFLean.Full.W.RESID415S
