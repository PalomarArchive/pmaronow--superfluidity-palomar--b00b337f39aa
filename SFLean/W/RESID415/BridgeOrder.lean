module

public import SFLean.Full.Contrib.RESID415.Bridge
public import SFLean.W.RESID4.KernelSeries

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID415
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID220
open SFLean.Full.Contrib.RESID330 SFLean.Full.Contrib.RESID415

theorem spectral_order_of_bridge_representation
    {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (a : ℕ → ℝ) (v : ℕ → Jet g j) (hv : Orthonormal ℂ (fun k => (v k).1))
    (t : ℝ) (hs : Summable (fun k => Real.exp (-t * a k)))
    (hfin : ∀ᵐ Z ∂(configLaw g j).prod (configLaw g j),
      bridgeKernel g r j W t Z.1 Z.2 ≠ ⊤)
    (hm : Measurable (fun Z : Config j × Config j => (bridgeKernel g r j W t Z.1 Z.2).toReal))
    (hp : ∀ u w : Scalar g j,
      Integrable (fun Z : Config j × Config j => star (u Z.1) *
        ((bridgeKernel g r j W t Z.1 Z.2).toReal : ℂ) * w Z.2)
        ((configLaw g j).prod (configLaw g j)) ∧
      (∫ Z : Config j × Config j, star (u Z.1) *
        ((bridgeKernel g r j W t Z.1 Z.2).toReal : ℂ) * w Z.2
        ∂((configLaw g j).prod (configLaw g j))) =
        ∑' k, (Real.exp (-t * a k) : ℂ) * inner ℂ u (v k).1 * inner ℂ (v k).1 w) :
    ∀ᵐ Z ∂(configLaw g j).prod (configLaw g j),
      (spectralHeatKernel a v t Z.1 Z.2).im = 0 ∧
        0 ≤ (spectralHeatKernel a v t Z.1 Z.2).re := by
  let := SFLean.Full.W.THW079.configLaw_sigmaFinite g j
  have hspec := SFLean.Full.W.RESID330.spectralHeatKernel_pairing a v hv t hs
  have he := SFLean.Full.W.RESID4.kernel_eq_of_absolute_pairings (configLaw g j)
    (fun Z : Config j × Config j => ((bridgeKernel g r j W t Z.1 Z.2).toReal : ℂ))
    (fun Z => spectralHeatKernel a v t Z.1 Z.2)
    (Complex.measurable_ofReal.comp hm)
    (SFLean.Full.W.RESID330.spectralHeatKernel_measurable a v t)
    (fun u w => (hp u w).1) (fun u w => (hspec u w).1)
    (fun u w => (hp u w).2.trans (hspec u w).2.symm)
  filter_upwards [he, hfin] with Z hZ _hfin
  rw [← hZ]
  exact ⟨Complex.ofReal_im _, ENNReal.toReal_nonneg⟩

theorem SpectralKernelOrderStatement_of_bridge
    (h : NativeBridgeSpectralRepresentationStatement) :
    SFLean.Full.Contrib.RESID4.SpectralKernelOrderStatement := by
  intro hfk g hg r j W hr hj hW a v hf t ht hs
  obtain ⟨hfin, hm, hp⟩ := h hfk g hg r j W hr hj hW a v hf t ht
  exact spectral_order_of_bridge_representation a v hf.2.2.1 t hs hfin hm hp

end SFLean.Full.W.RESID415
