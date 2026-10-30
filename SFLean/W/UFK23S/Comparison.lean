module

public import SFLean.W.UFK23S.WeightedPairing
public import SFLean.W.UFK23S.Deficit
public import SFLean.Full.Contrib.HFKA02.Nodes

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK23S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open SFLean.Full.Contrib.HFKA02 SFLean.Full.Contrib.UFK23
open SFLean.Full.W.HFKA02

theorem FreeIncrementComparisonStatement_holds :
    SFLean.Full.Contrib.HFKA02.FreeIncrementComparisonStatement := by
  intro ι _ _ G hG _ P hP t ht g
  let S := brownianSampleLaw ι
  let e₀ := SFLean.Full.W.UFK23.pullStart (ι := ι)
  let e₁ := SFLean.Full.W.UFK23.pullEnd (ι := ι) t
  let w (p : BrownianSample ι) : ℝ :=
    bridgeAverage G ⟨t, ht⟩ (p.1, brownianEndpoint ι t p)
  have hw : Measurable w :=
    (bridgeAverage_measurable G hG ⟨t, ht⟩).comp
      (brownianPair_preserving (ι := ι) ⟨t, ht⟩).measurable
  have hbound (p : BrownianSample ι) : w p ∈ Icc (0 : ℝ) 1 :=
    bridgeAverage_mem_Icc G hG ⟨t, ht⟩ (p.1, brownianEndpoint ι t p)
  have hkernel :
      (∫ p, (w p : ℂ) *
        (star (e₀ (g : EuclideanL2 ι) p) * e₁ (g : EuclideanL2 ι) p) ∂S) =
        inner ℂ g (P t g) := by
    calc
      _ = ∫ p : BrownianSample ι, (w p : ℂ) *
          (star ((g : EuclideanL2 ι) p.1) *
            (g : EuclideanL2 ι) (brownianEndpoint ι t p)) ∂S := by
        apply integral_congr_ae
        filter_upwards [SFLean.Full.W.UFK23.pullStart_ae (ι := ι) (g : EuclideanL2 ι),
          SFLean.Full.W.UFK23.pullEnd_ae (ι := ι) t (g : EuclideanL2 ι)] with p h₀ h₁
        rw [h₀, h₁]
      _ = ∫ z, kernelPair (euclideanLaw ι)
          (euclideanKernel ι (fun _ => 1) G (fun _ => 0) ⟨t, ht⟩)
          (g : EuclideanL2 ι) (g : EuclideanL2 ι) z
          ∂((euclideanLaw ι).prod (euclideanLaw ι)) :=
        (kernel_pairing_eq_weighted G hG ⟨t, ht⟩ _ _).symm
      _ = inner ℂ g (P t g) := (hP.1 t ht g g).2.symm
  have hle := weighted_pairing_deficit S
    (e₀ (g : EuclideanL2 ι)) (e₁ (g : EuclideanL2 ι)) w hw hbound
  rw [hkernel] at hle
  rw [e₀.norm_map, e₁.norm_map] at hle
  change ‖e₀ (g : EuclideanL2 ι) - e₁ (g : EuclideanL2 ι)‖^2 ≤
    2*(‖g‖^2+‖g‖^2) - 4*(inner ℂ g (P t g)).re at hle
  have hreal : ‖e₀ (g : EuclideanL2 ι) - e₁ (g : EuclideanL2 ι)‖^2 ≤
      4*(‖g‖^2 - (inner ℂ g (P t g)).re) := by
    nlinarith only [hle]
  rw [SFLean.Full.W.UFK23.freeIncrementEnergy_eq_pathNorm]
  exact ENNReal.ofReal_le_ofReal hreal

end SFLean.Full.W.UFK23S
