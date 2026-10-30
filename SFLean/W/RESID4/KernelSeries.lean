module

public import SFLean.Full.Contrib.RESID4.KernelSeries
public import SFLean.W.THW079.Configuration
public import SFLean.W.RESID04.Separation
public import SFLean.W.RESID04.StateTests
public import SFLean.W.RESID330.Series

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID4

open SFLean.Full.W.THW079 SFLean.Full.Contrib.RESID4

theorem NuclearKernelStatement_holds : NuclearKernelStatement := by
  intro X _ μ _ c u v hs
  let F : ℕ → X × X → ℂ := fun k z => c k * u k z.1 * star (v k z.2)
  have hF (k : ℕ) : MemLp (F k) 2 (μ.prod μ) := by
    have h := (memLp_tensor (u k) (star (v k))).const_mul (c k)
    apply h.ae_eq
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_star (v k))] with z hz
    change c k * (u k z.1 * (star (v k)) z.2) = F k z
    simp only [F, hz, Pi.star_apply, mul_assoc]
  let f : ℕ → Lp ℂ 2 (μ.prod μ) := fun k => (hF k).toLp (F k)
  have hn (k : ℕ) : ‖f k‖ ≤ ‖c k‖ * ‖u k‖ * ‖v k‖ := by
    have hh : ‖f k‖ ≤ ‖c k‖ * ‖tensorScalar (u k) (v k)‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(hF k).coeFn_toLp, coe_tensorScalar (u k) (v k)] with z hf ht
      change f k z = _ at hf
      rw [hf, ht]
      simp only [F, norm_mul, norm_star, mul_assoc, le_refl]
    simpa only [norm_tensorScalar, mul_assoc] using hh
  have hsum : Summable (fun k => ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn hs
  have hfin : (∑' k, ‖f k‖ₑ) ≠ ⊤ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr hsum
  apply (Lp.memLp (∑' k, f k)).ae_eq
  filter_upwards [Lp.coeFn_tsum hfin,
    ae_all_iff.mpr (fun k => (hF k).coeFn_toLp)] with z hz ht
  exact hz.trans (tsum_congr ht)

/-- Equality of all absolutely integrable L2 pairings determines a measurable
kernel; no prior global square integral is required. -/
theorem kernel_eq_of_absolute_pairings {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K L : X × X → ℂ)
    (hK : Measurable K) (hL : Measurable L)
    (hiK : ∀ u w : Lp ℂ 2 μ,
      Integrable (fun z : X × X => star (u z.1) * K z * w z.2) (μ.prod μ))
    (hiL : ∀ u w : Lp ℂ 2 μ,
      Integrable (fun z : X × X => star (u z.1) * L z * w z.2) (μ.prod μ))
    (he : ∀ u w : Lp ℂ 2 μ,
      (∫ z : X × X, star (u z.1) * K z * w z.2 ∂μ.prod μ) =
      ∫ z : X × X, star (u z.1) * L z * w z.2 ∂μ.prod μ) :
    K =ᵐ[μ.prod μ] L := by
  have hrect (A : X × X → ℂ)
      (hi : ∀ u w : Lp ℂ 2 μ,
        Integrable (fun z : X × X => star (u z.1) * A z * w z.2) (μ.prod μ))
      (s t : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
      (ht : MeasurableSet t) (hμt : μ t ≠ ⊤) :
      IntegrableOn A (s ×ˢ t) (μ.prod μ) ∧
      (∫ z in s ×ˢ t, A z ∂μ.prod μ) =
        ∫ z : X × X, star ((indicatorConstLp 2 hs hμs (1 : ℂ)) z.1) * A z *
          (indicatorConstLp 2 ht hμt (1 : ℂ)) z.2 ∂μ.prod μ := by
    have hh := RESID04.indicator_tests_ae μ μ s t hs ht hμs hμt A
    refine ⟨(integrable_indicator_iff (hs.prod ht)).mp
      ((hi _ _).congr hh), ?_⟩
    rw [integral_congr_ae hh, integral_indicator (hs.prod ht)]
  have hlocal : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K (x,y) = L (x,y) := by
    apply RESID04.local_kernel_eq_of_rectangles
      (fun s t hs hμs ht hμt => (hrect K hiK s t hs hμs ht hμt).1)
      (fun s t hs hμs ht hμt => (hrect L hiL s t hs hμs ht hμt).1)
    intro s t hs hμs ht hμt
    rw [(hrect K hiK s t hs hμs ht hμt).2,
      (hrect L hiL s t hs hμs ht hμt).2, he]
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hK hL)).mpr hlocal

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID330

theorem spectralHeatKernel_memLp {g : Geometry} {j : ℕ}
    (a : ℕ → ℝ) (v : ℕ → Jet g j)
    (hv : Orthonormal ℂ (fun k => (v k).1)) (t : ℝ)
    (hs : Summable (fun k => Real.exp (-t * a k))) :
    MemLp (fun z : Config j × Config j => spectralHeatKernel a v t z.1 z.2)
      2 ((configLaw g j).prod (configLaw g j)) := by
  let := THW079.configLaw_sigmaFinite g j
  apply NuclearKernelStatement_holds (Config j) (configLaw g j)
    (fun k => (Real.exp (-t * a k) : ℂ)) (fun k => (v k).1) (fun k => (v k).1)
  simpa only [hv.norm_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] using hs

end SFLean.Full.W.RESID4
