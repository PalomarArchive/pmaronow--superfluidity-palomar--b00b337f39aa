module

public import SFLean.W.UFK03S.BridgeRows
public import SFLean.W.UFK03S.Continuity

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK03S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK03S

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pathIntegrand_integrable (G : Set (Euclidean ι)) (hG : IsOpen G)
    (t : ℝ) (f g : EuclideanL2 ι) :
    Integrable (fun p => pathIntegrand G f g p.1 (motion t p)) (sampleLaw ι) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (pullStart g)
    (survivalMultiplier G hG t (pullEnd t f))).congr
  filter_upwards [pullStart_ae g, pullEnd_ae t f,
    survivalMultiplier_ae G hG t (pullEnd t f)] with p hs he hm
  rw [RCLike.inner_apply, hs, hm]
  by_cases hp : p ∈ survival G t
  · simp only [indicator_of_mem hp]
    rw [he]
    have hh : motion t p ∈ {γ | UFK04.pathStaysIn G γ} := hp
    rw [pathIntegrand, indicator_of_mem hh]
    simp only [endpoint, starRingEnd_apply]
    ring
  · rw [indicator_of_notMem hp]
    have hh : motion t p ∉ {γ | UFK04.pathStaysIn G γ} := hp
    rw [pathIntegrand, indicator_of_notMem hh]
    simp

theorem EuclideanZeroWienerPairingStatement_holds : EuclideanZeroWienerPairingStatement := by
  intro ι _ _ G hG hb t ht f g hi
  let : SFinite (euclideanLaw ι) := euclideanLaw_sFinite
  let : IsProbabilityMeasure (coordinateLaw ι) := coordinateLaw_probability
  rw [killed_inner_eq_integral, sampleLaw, integral_prod _ hi,
    integral_prod _ (pathIntegrand_integrable G hG t (f : EuclideanL2 ι) (g : EuclideanL2 ι))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (∫ y, kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0) ⟨t, ht⟩) f g (x, y)
      ∂euclideanLaw ι) =
    ∫ w, star ((g : EuclideanL2 ι) x) *
      pathEnd G (f : EuclideanL2 ι) (motion t (x, w)) ∂coordinateLaw ι
  rw [integral_const_mul, bridge_row_eq_motion G hG ⟨t, ht⟩ x (f : EuclideanL2 ι)
    (physical_integrable G hG hb f), ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by simp only [kernelPair]; ring

theorem EuclideanZeroContinuityStatement_holds :
    SFLean.Full.Contrib.UFK.EuclideanZeroContinuityStatement :=
  EuclideanZeroContinuityStatement_of_wiener EuclideanZeroWienerPairingStatement_holds

end SFLean.Full.W.UFK03S
