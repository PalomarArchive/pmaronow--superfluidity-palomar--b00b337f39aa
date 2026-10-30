module

public import SFLean.W.RTW018.AuxiliaryTransfer
public import SFLean.W.RTW018.ConditionalBound

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW018

open SFLean.Full.Routes

theorem GeneralDyadicPeriodicStatement_holds :
    SFLean.Full.Routes.GeneralDyadicPeriodicStatement := by
  intro Ω m μ N G hcontext u k K hk hkK w
  haveI : IsProbabilityMeasure μ := hcontext.1
  have hN : @Measurable Ω Noise m inferInstance N := hcontext.2.1
  have hG : G ≤ m := hcontext.2.2.2.1
  have hF : dyadicPast G N u ≤ m :=
    sup_le hG ((MeasurableSpace.comap_mono (revealed_le u)).trans hN.comap_le)
  let E : Set Ω := N ⁻¹' periodicEvent K (u+k) w
  have hE : MeasurableSet[m] E := hN (measurableSet_periodicEvent K (u+k) w)
  let c : ℝ := 4*cdensity^2*(k:ℝ)^(-(3:ℝ)/2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb : ∀ A, MeasurableSet[dyadicPast G N u] A →
      μ (A ∩ E) ≤ ENNReal.ofReal c * μ A := by
    intro A hA
    exact @independent_extension_domination Ω m μ N G hcontext u
      (periodicEvent K (u+k) w) (measurableSet_periodicEvent K (u+k) w)
      (ENNReal.ofReal c) (canonical_periodic_domination u k K hk hkK w) A hA
  have h := @condExp_indicator_le_of_measure Ω m μ inferInstance
    (dyadicPast G N u) hF E hE c hc hb
  have heq : E.indicator (fun _ => (1:ℝ)) =
      (fun a => if (fun j => (⌊position (N a) j (u+k)⌋ : ZMod K)) = w
        then (1:ℝ) else 0) := by
    funext a
    simp only [E, periodicEvent, Set.indicator_apply, Set.mem_preimage, Set.mem_setOf_eq]
  rw [heq] at h
  exact h

end SFLean.Full.W.RTW018
