module

public import SFLean.W.RESID321.Bridge
public import SFLean.W.THW020.Multiplication

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID321
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID202 SFLean.Full.Contrib.RESID321

theorem isClosed_ae_zero_off {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (hS : MeasurableSet S) :
    IsClosed {v : Lp ℂ 2 μ | ∀ᵐ x ∂μ, x ∉ S → v x = 0} := by
  classical
  let w : α → ℝ := Sᶜ.indicator (fun _ => 1)
  have hw : Measurable w := measurable_const.indicator hS.compl
  have hC : ∀ x, |w x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ S <;> simp [w, hx]
  let T := THW020.boundedMultiplier μ w hw 1 hC
  have hiff (v : Lp ℂ 2 μ) : (∀ᵐ x ∂μ, x ∉ S → v x = 0) ↔ T v = 0 := by
    constructor
    · intro hv
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      filter_upwards [THW020.boundedMultiplier_coeFn μ w hw 1 hC v, hv] with x hx hvx
      change T v x = 0
      rw [hx]
      by_cases hxs : x ∈ S <;> simp [w, hxs, hvx]
    · intro hv
      have hz := Lp.eq_zero_iff_ae_eq_zero.mp hv
      filter_upwards [THW020.boundedMultiplier_coeFn μ w hw 1 hC v, hz] with x hx hzx hxs
      rw [hx] at hzx
      simpa [w, hxs] using hzx
  have heq : {v : Lp ℂ 2 μ | ∀ᵐ x ∂μ, x ∉ S → v x = 0} = {v | T v = 0} :=
    Set.ext hiff
  rw [heq]
  exact isClosed_eq T.continuous continuous_const

theorem smoothCore_scalar_zero_off_nativeRegion (g : Geometry) (O : Set Point)
    (u : Jet g 1) (hu : u ∈ smoothCore g 0 1 O true) :
    ∀ᵐ X ∂configLaw g 1, X 0 ∉ nativeRegion g O → u.1 X = 0 := by
  obtain ⟨f, hc, hp, _, hs, _, hf, hd, rfl⟩ := hu
  filter_upwards [hf.coeFn_toLp] with X hX hnot
  rw [hX]
  by_contra hn
  apply hnot
  cases g with
  | torus L => exact smooth_periodic_nonzero_mem_nativeRegion L O X f hc.continuous hp hs hn
  | container U => exact ((hs (subset_closure hn)).1 0).2

theorem formDomain_scalar_zero_off_nativeRegion (g : Geometry) (O : Set Point)
    (hO : IsOpen O) (u : Jet g 1) (hu : u ∈ formDomain g 0 1 O true) :
    ∀ᵐ X ∂configLaw g 1, X 0 ∉ nativeRegion g O → u.1 X = 0 := by
  have hmeas : MeasurableSet {X : Config 1 | X 0 ∈ nativeRegion g O} :=
    (nativeRegion_isOpen g hO).measurableSet.preimage (measurable_pi_apply 0)
  exact closure_minimal
    (fun v hv => smoothCore_scalar_zero_off_nativeRegion g O v hv)
    ((isClosed_ae_zero_off (configLaw g 1) _ hmeas).preimage continuous_fst) hu

theorem modeDensity_zero_off_nativeRegion (g : Geometry) (O : Set Point)
    (hO : IsOpen O) (e : ℕ → ℝ) (u : ℕ → Jet g 1) (hu : OneParticleModes g O e u)
    (s : SFLean.Full.Defs.Paths.Duration) :
    ∀ᵐ X ∂configLaw g 1, X 0 ∉ nativeRegion g O → modeDensity g e u s X = 0 := by
  have hk := fun k => formDomain_scalar_zero_off_nativeRegion g O hO (u k) (hu.2.2 k).1
  filter_upwards [ae_all_iff.mpr hk] with X hX hnot
  simp only [modeDensity, hX _ hnot, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, ENNReal.ofReal_zero, mul_zero, tsum_zero]

end SFLean.Full.W.RESID321
