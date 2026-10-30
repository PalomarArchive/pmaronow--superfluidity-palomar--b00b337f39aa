module

public import SFLean.W.RESID330.Series
public import SFLean.W.RESID330.TorusTrace

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID330
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID220
open SFLean.Full.Contrib.RESID330

def positiveSpectralKernel {g : Geometry} {j : ℕ}
    (a : ℕ → ℝ) (v : ℕ → Jet g j) (t : ℝ) (X Y : Config j) : ℝ :=
  max 0 (spectralHeatKernel a v t X Y).re

theorem positiveSpectralKernel_measurable {g : Geometry} {j : ℕ}
    (a : ℕ → ℝ) (v : ℕ → Jet g j) (t : ℝ) :
    Measurable (Function.uncurry (positiveSpectralKernel a v t)) :=
  measurable_const.max (spectralHeatKernel_measurable a v t).re

theorem positiveSpectralKernel_nonneg {g : Geometry} {j : ℕ}
    (a : ℕ → ℝ) (v : ℕ → Jet g j) (t : ℝ) (X Y : Config j) :
    0 ≤ positiveSpectralKernel a v t X Y := le_max_left _ _

theorem positiveSpectralKernel_eq_ae {g : Geometry} {j : ℕ}
    (a : ℕ → ℝ) (v : ℕ → Jet g j) (t : ℝ)
    (hp : ∀ᵐ Z ∂(configLaw g j).prod (configLaw g j),
      (spectralHeatKernel a v t Z.1 Z.2).im = 0 ∧
        0 ≤ (spectralHeatKernel a v t Z.1 Z.2).re) :
    ∀ᵐ Z ∂(configLaw g j).prod (configLaw g j),
      (positiveSpectralKernel a v t Z.1 Z.2 : ℂ) =
        spectralHeatKernel a v t Z.1 Z.2 := by
  filter_upwards [hp] with Z hZ
  apply Complex.ext
  · simp only [positiveSpectralKernel, max_eq_right hZ.2, Complex.ofReal_re]
  · simpa only [Complex.ofReal_im] using hZ.1.symm

theorem positiveHeatPairing_of_spectral_order {g : Geometry} {j : ℕ}
    (a : ℕ → ℝ) (v : ℕ → Jet g j)
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (hs : ∀ t, 0 < t → Summable (fun k => Real.exp (-t * a k)))
    (hp : ∀ t, 0 < t → ∀ᵐ Z ∂(configLaw g j).prod (configLaw g j),
      (spectralHeatKernel a v t Z.1 Z.2).im = 0 ∧
        0 ≤ (spectralHeatKernel a v t Z.1 Z.2).re) :
    PositiveHeatPairing g j a v (positiveSpectralKernel a v) := by
  intro t ht
  refine ⟨positiveSpectralKernel_measurable a v t,
    positiveSpectralKernel_nonneg a v t, ?_⟩
  intro u w
  have he := positiveSpectralKernel_eq_ae a v t (hp t ht)
  have hi := spectralHeatKernel_pairing a v hv t (hs t ht) u w
  have he' : (fun Z : Config j × Config j => star (u Z.1) *
      (positiveSpectralKernel a v t Z.1 Z.2 : ℂ) * w Z.2) =ᵐ[
        (configLaw g j).prod (configLaw g j)]
      (fun Z => star (u Z.1) * spectralHeatKernel a v t Z.1 Z.2 * w Z.2) :=
    he.mono fun Z hZ => by dsimp only; rw [hZ]
  exact ⟨hi.1.congr he'.symm, (integral_congr_ae he').trans hi.2⟩

theorem PositiveHeatKernelStatement_of_trace_and_order
    (hs : LabelledHeatTraceSummabilityStatement)
    (hp : SpectralHeatKernelOrderStatement) :
    SFLean.Full.Contrib.RESID3.PositiveHeatKernelStatement := by
  intro hfk g hg r j W hr hj hW a v hf
  have htrace := hs g hg r j W hr hj hW a v hf
  refine ⟨positiveSpectralKernel a v,
    positiveHeatPairing_of_spectral_order a v hf.2.2.1 htrace ?_⟩
  exact fun t ht => hp hfk g hg r j W hr hj hW a v hf t ht (htrace t ht)

theorem TorusPositiveHeatKernelStatement_of_order
    (hp : SpectralHeatKernelOrderStatement) : TorusPositiveHeatKernelStatement := by
  intro hfk L hg r j W hr hj hW a v hf
  have hs := torus_labelled_heat_summable L r j hj W hW a v hf
  refine ⟨positiveSpectralKernel a v,
    positiveHeatPairing_of_spectral_order a v hf.2.2.1 hs ?_⟩
  exact fun t ht => hp hfk (.torus L) hg r j W hr hj hW a v hf t ht (hs t ht)

theorem PositiveHeatKernelStatement_of_residuals
    (hc : ContainerLabelledHeatTraceSummabilityStatement)
    (hp : SpectralHeatKernelOrderStatement) :
    SFLean.Full.Contrib.RESID3.PositiveHeatKernelStatement :=
  PositiveHeatKernelStatement_of_trace_and_order
    (LabelledHeatTraceSummabilityStatement_of_container hc) hp

end SFLean.Full.W.RESID330
