module

public import SFLean.W.THW079.Configuration

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP05
open SFLean.Full.Thermal.Energy

theorem tailHead_preserving (g : Geometry) (n : ℕ) :
    MeasurePreserving (fun Y : Config (n+1) => (Fin.tail Y, Y 0))
      (configLaw g (n+1)) ((configLaw g n).prod (pointLaw g)) := by
  have := THW079.pointLaw_sigmaFinite g
  have := THW079.configLaw_sigmaFinite g n
  have hp := (Measure.measurePreserving_swap (μ := pointLaw g) (ν := configLaw g n)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => pointLaw g) 0)
  simpa only [Function.comp_def, configLaw, MeasurableEquiv.piFinSuccAbove_apply,
    Fin.zero_succAbove, Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply, Prod.swap_prod_mk] using hp

theorem tail_quasi (g : Geometry) (n : ℕ) :
    Measure.QuasiMeasurePreserving (Fin.tail : Config (n+1) → Config n)
      (configLaw g (n+1)) (configLaw g n) := by
  have := THW079.pointLaw_sigmaFinite g
  have := THW079.configLaw_sigmaFinite g n
  exact Measure.quasiMeasurePreserving_fst.comp (tailHead_preserving g n).quasiMeasurePreserving

theorem head_quasi (g : Geometry) (n : ℕ) :
    Measure.QuasiMeasurePreserving (fun Y : Config (n+1) => Y 0)
      (configLaw g (n+1)) (pointLaw g) := by
  have := THW079.pointLaw_sigmaFinite g
  have := THW079.configLaw_sigmaFinite g n
  exact Measure.quasiMeasurePreserving_snd.comp (tailHead_preserving g n).quasiMeasurePreserving

def headTensor (g : Geometry) (n : ℕ) (h : Lp ℂ 2 (pointLaw g)) :
    Scalar g n →L[ℂ] Scalar g (n+1) := by
  letI := THW079.pointLaw_sigmaFinite g
  letI := THW079.configLaw_sigmaFinite g n
  exact (Lp.compMeasurePreservingₗᵢ ℂ _ (tailHead_preserving g n)).toContinuousLinearMap.comp
    (THW079.tensorRight h)

theorem headTensor_coe (g : Geometry) (n : ℕ) (h : Lp ℂ 2 (pointLaw g)) (u : Scalar g n) :
    headTensor g n h u =ᵐ[configLaw g (n+1)] fun Y => u (Fin.tail Y) * h (Y 0) := by
  have := THW079.pointLaw_sigmaFinite g
  have := THW079.configLaw_sigmaFinite g n
  exact (Lp.coeFn_compMeasurePreserving (THW079.tensorScalar u h) (tailHead_preserving g n)).trans
    ((tailHead_preserving g n).quasiMeasurePreserving.ae_eq_comp (THW079.coe_tensorScalar u h))

theorem headTensor_norm (g : Geometry) (n : ℕ) (h : Lp ℂ 2 (pointLaw g)) (u : Scalar g n) :
    ‖headTensor g n h u‖ = ‖u‖ * ‖h‖ := by
  have := THW079.pointLaw_sigmaFinite g
  have := THW079.configLaw_sigmaFinite g n
  change ‖Lp.compMeasurePreserving _ (tailHead_preserving g n) (THW079.tensorScalar u h)‖ = _
  rw [Lp.norm_compMeasurePreserving, THW079.norm_tensorScalar]

theorem headTensor_toLp_coe (g : Geometry) (n : ℕ) {h : Point → ℂ}
    (hh : MemLp h 2 (pointLaw g)) (u : Scalar g n) :
    headTensor g n (hh.toLp h) u =ᵐ[configLaw g (n+1)] fun Y => u (Fin.tail Y) * h (Y 0) := by
  filter_upwards [headTensor_coe g n (hh.toLp h) u,
    (head_quasi g n).ae_eq_comp hh.coeFn_toLp] with Y hY hhead
  change hh.toLp h (Y 0) = h (Y 0) at hhead
  rw [hY, hhead]

end SFLean.Full.W.DEDUP05
