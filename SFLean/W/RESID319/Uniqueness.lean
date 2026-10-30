module

public import SFLean.W.RESID06.Spectral

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID319
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID06
open SFLean.Full.Thermal.Energy

theorem native_heat_unique (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    [CompleteSpace (nativeCarrier q J)]
    (K L : Thermal.Sandwich.Hamiltonian (nativeCarrier q J) ℕ)
    (hK : Thermal.Sandwich.HeatRegular K) (hL : Thermal.Sandwich.HeatRegular L)
    (hbK : NativeEigenbasis q J W K) (hbL : NativeEigenbasis q J W L)
    (t : ℝ) (ht : 0 < t) : Thermal.Sandwich.heat K t = Thermal.Sandwich.heat L t := by
  have h := SDX036.heat_intertwining K L hK hL (ContinuousLinearMap.id ℂ (nativeCarrier q J))
    (fun k j hne => ?_) t ht
  · simpa only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using h
  · obtain ⟨u, hu, hs⟩ := hbK k
    obtain ⟨v, hv, hvv⟩ := hbL j
    change inner ℂ (L.basis j).val (K.basis k).val = 0
    rw [← hs, ← hvv]
    exact RESID06.weakEigenvector_inner_eq_zero hv hu hne

end SFLean.Full.W.RESID319
