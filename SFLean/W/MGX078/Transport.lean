module

public import SFLean.Full.Magnetic.OpenSetNodes
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX078

section Transport
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {S : Set X} {T : Set Y} {a : Y → X}

theorem maskedMemLp (hT : MeasurableSet T)
    (ha : MeasurePreserving a (ν.restrict T) (μ.restrict S)) (f : Lp ℂ 2 μ) :
    MemLp (T.indicator (fun y => f (a y))) 2 ν := by
  apply (memLp_indicator_iff_restrict hT).mpr
  exact ((Lp.memLp f).restrict S).comp_measurePreserving ha

def maskedPullbackFn (hT : MeasurableSet T)
    (ha : MeasurePreserving a (ν.restrict T) (μ.restrict S))
    (f : Lp ℂ 2 μ) : Lp ℂ 2 ν :=
  (maskedMemLp hT ha f).toLp _

theorem maskedPullbackFn_coe (hT : MeasurableSet T)
    (ha : MeasurePreserving a (ν.restrict T) (μ.restrict S)) (f : Lp ℂ 2 μ) :
    maskedPullbackFn hT ha f =ᵐ[ν] T.indicator (fun y => f (a y)) :=
  MemLp.coeFn_toLp _

theorem maskedPullbackFn_norm_le (hT : MeasurableSet T)
    (ha : MeasurePreserving a (ν.restrict T) (μ.restrict S)) (f : Lp ℂ 2 μ) :
    ‖maskedPullbackFn hT ha f‖ ≤ ‖f‖ := by
  rw [maskedPullbackFn, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hT]
  change (eLpNorm (⇑f ∘ a) 2 (ν.restrict T)).toReal ≤ ‖f‖
  rw [eLpNorm_comp_measurePreserving ((Lp.memLp f).restrict S).aestronglyMeasurable ha]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure f Measure.restrict_le_self)

def maskedPullback (hT : MeasurableSet T)
    (ha : MeasurePreserving a (ν.restrict T) (μ.restrict S)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := maskedPullbackFn hT ha
      map_add' := by
        intro f g
        apply Lp.ext
        have h := ha.quasiMeasurePreserving.ae
          (ae_restrict_of_ae (Lp.coeFn_add f g))
        rw [ae_restrict_iff' hT] at h
        filter_upwards [maskedPullbackFn_coe hT ha (f + g),
          maskedPullbackFn_coe hT ha f, maskedPullbackFn_coe hT ha g,
          Lp.coeFn_add (maskedPullbackFn hT ha f) (maskedPullbackFn hT ha g), h]
          with y hfg hf hg hadd hy
        change maskedPullbackFn hT ha (f + g) y =
          (maskedPullbackFn hT ha f + maskedPullbackFn hT ha g) y
        rw [hfg, hadd]
        change _ = maskedPullbackFn hT ha f y + maskedPullbackFn hT ha g y
        rw [hf, hg]
        by_cases hyt : y ∈ T
        · simp only [indicator_of_mem hyt]
          exact hy hyt
        · simp [indicator_of_notMem hyt]
      map_smul' := by
        intro c f
        apply Lp.ext
        have h := ha.quasiMeasurePreserving.ae
          (ae_restrict_of_ae (Lp.coeFn_smul c f))
        rw [ae_restrict_iff' hT] at h
        filter_upwards [maskedPullbackFn_coe hT ha (c • f),
          maskedPullbackFn_coe hT ha f,
          Lp.coeFn_smul c (maskedPullbackFn hT ha f), h] with y hcf hf hc hy
        change maskedPullbackFn hT ha (c • f) y = (c • maskedPullbackFn hT ha f) y
        rw [hcf, hc]
        change _ = c • maskedPullbackFn hT ha f y
        rw [hf]
        by_cases hyt : y ∈ T
        · simp only [indicator_of_mem hyt]
          exact hy hyt
        · simp [indicator_of_notMem hyt] }
    1 (by intro f; simpa using maskedPullbackFn_norm_le hT ha f)

theorem maskedPullback_coe (hT : MeasurableSet T)
    (ha : MeasurePreserving a (ν.restrict T) (μ.restrict S)) (f : Lp ℂ 2 μ) :
    maskedPullback hT ha f =ᵐ[ν] T.indicator (fun y => f (a y)) :=
  maskedPullbackFn_coe hT ha f

theorem maskedPullback_norm_le (hT : MeasurableSet T)
    (ha : MeasurePreserving a (ν.restrict T) (μ.restrict S)) (f : Lp ℂ 2 μ) :
    ‖maskedPullback hT ha f‖ ≤ ‖f‖ :=
  maskedPullbackFn_norm_le hT ha f

theorem maskedPullback_supported (hT : MeasurableSet T)
    (ha : MeasurePreserving a (ν.restrict T) (μ.restrict S)) (f : Lp ℂ 2 μ) :
    Magnetic.Supported ν T (maskedPullback hT ha f) := by
  filter_upwards [maskedPullback_coe hT ha f] with y hy hyt
  rw [hy, indicator_of_notMem hyt]

theorem maskedPullback_inverse (hS : MeasurableSet S) (hT : MeasurableSet T)
    (ha : MeasurePreserving a (ν.restrict T) (μ.restrict S)) {b : X → Y}
    (hb : MeasurePreserving b (μ.restrict S) (ν.restrict T))
    (hbT : MapsTo b S T) (hab : ∀ x ∈ S, a (b x) = x)
    (f : Lp ℂ 2 μ) (hf : Magnetic.Supported μ S f) :
    maskedPullback hS hb (maskedPullback hT ha f) = f := by
  apply Lp.ext
  have h := hb.quasiMeasurePreserving.ae
    (ae_restrict_of_ae (maskedPullback_coe hT ha f))
  rw [ae_restrict_iff' hS] at h
  filter_upwards [maskedPullback_coe hS hb (maskedPullback hT ha f), h, hf]
    with x hx he hf
  by_cases hxs : x ∈ S
  · rw [hx, indicator_of_mem hxs, he hxs, indicator_of_mem (hbT hxs), hab x hxs]
  · rw [hx, indicator_of_notMem hxs, hf hxs]

theorem maskedPullback_norm_eq (hS : MeasurableSet S) (hT : MeasurableSet T)
    (ha : MeasurePreserving a (ν.restrict T) (μ.restrict S)) {b : X → Y}
    (hb : MeasurePreserving b (μ.restrict S) (ν.restrict T))
    (hbT : MapsTo b S T) (hab : ∀ x ∈ S, a (b x) = x)
    (f : Lp ℂ 2 μ) (hf : Magnetic.Supported μ S f) :
    ‖maskedPullback hT ha f‖ = ‖f‖ := by
  apply le_antisymm (maskedPullback_norm_le hT ha f)
  have h := maskedPullback_norm_le hS hb (maskedPullback hT ha f)
  rwa [maskedPullback_inverse hS hT ha hb hbT hab f hf] at h

end Transport
end SFLean.Full.W.MGX078
