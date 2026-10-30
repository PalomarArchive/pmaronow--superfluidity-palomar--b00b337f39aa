module

public import SFLean.Full.Contrib.ACAL21.Coordinates
public import SFLean.W.RESID14.Tensor
public import SFLean.W.THW079.Configuration
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID204
open Thermal.Energy Contrib.ACAL21

def mapBasis {E F I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis I ℂ E) (e : E ≃ₗᵢ[ℂ] F) : HilbertBasis I ℂ F :=
  HilbertBasis.ofRepr (e.symm.trans b.repr)

@[simp] theorem mapBasis_apply {E F I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis I ℂ E) (e : E ≃ₗᵢ[ℂ] F) (i : I) :
    mapBasis b e i = e (b i) := by
  classical
  rfl

def pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let h := he.symm e
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he) ?_
  intro f
  refine ⟨Lp.compMeasurePreserving e.symm h f, ?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving e.symm h f) he,
    he.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f h)] with x hx hy
  exact hx.trans (hy.trans (congrArg f (e.symm_apply_apply x)))

theorem pullback_coe {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν)
    (f : Lp ℂ 2 ν) : pullback e he f =ᵐ[μ] fun x => f (e x) :=
  Lp.coeFn_compMeasurePreserving f he

def configProductBasis {g : Geometry} {n k : ℕ} {I J : Type*} [Countable I]
    (a : HilbertBasis I ℂ (Scalar g n)) (b : HilbertBasis J ℂ (Scalar g k)) :
    HilbertBasis (I × J) ℂ (Scalar g (n+k)) := by
  let := THW079.configLaw_sigmaFinite g n
  let := THW079.configLaw_sigmaFinite g k
  let : MeasureTheory.IsSeparable (configLaw g n) := inferInstance
  exact mapBasis (RESID14.tensorBasis a b)
    (pullback (THW079.splitConfig n k) (THW079.splitConfig_preserving g n k))

theorem configProductBasis_rule {g : Geometry} {n k : ℕ} {I J : Type} [Countable I]
    (a : HilbertBasis I ℂ (Scalar g n)) (b : HilbertBasis J ℂ (Scalar g k)) :
    ProductRule a b (configProductBasis a b) := by
  let := THW079.configLaw_sigmaFinite g n
  let := THW079.configLaw_sigmaFinite g k
  let : MeasureTheory.IsSeparable (configLaw g n) := inferInstance
  intro q
  have h := pullback_coe (THW079.splitConfig n k)
    (THW079.splitConfig_preserving g n k) (RESID14.tensorBasis a b q)
  have h' := (THW079.splitConfig_preserving g n k).symm (THW079.splitConfig n k)
    |>.quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [h', RESID14.tensorBasis_coe a b q] with z hz hz'
  simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] at hz
  change (pullback (THW079.splitConfig n k) (THW079.splitConfig_preserving g n k)
    (RESID14.tensorBasis a b q)) (Fin.append z.1 z.2) = _ at hz
  simpa only [configProductBasis, mapBasis_apply] using hz.trans hz'

end SFLean.Full.W.RESID204
