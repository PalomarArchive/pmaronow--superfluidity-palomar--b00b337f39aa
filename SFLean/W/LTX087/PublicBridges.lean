module

public import SFLean.Full.Torus.UpstreamContracts

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.LTX087

open SFLean.Full.Defs.Paths
open SFLean.Full.Torus

theorem configuration_nonempty {N : ℕ} {L : Length} {a : ℝ}
    (h : configurationNonempty N L.val a) : (allowed N L a).Nonempty := by
  obtain ⟨hL, h⟩ := h
  exact h

theorem physical_free_energy_eq (N : ℕ) (L : Length) (a : ℝ)
    (T : SFLean.Full.Operators.Temperature) :
    physicalFreeEnergy N L.val a T.val = SFLean.Full.Operators.torusFreeEnergy N L a T := by
  funext θ
  simp only [physicalFreeEnergy, L.property, T.property, and_self, dite_true]

theorem response_eq_fluid (N : ℕ) (L : Length) (a : ℝ)
    (T : SFLean.Full.Operators.Temperature) (hN : 0 < N) :
    response N L.val a T.val = SFLean.Full.Challenge.Stiffness.fluid N L a T := by
  simp only [response, hN, L.property, T.property, and_self, dite_true]
  rfl

theorem temperature_threshold_eq (α0 a ρ : ℝ) :
    SFLean.Full.Challenge.Stiffness.temperatureThreshold α0 a ρ = Tstar α0 a ρ := by
  unfold SFLean.Full.Challenge.Stiffness.temperatureThreshold
    SFLean.Full.Challenge.Stiffness.densityScale Tstar SFLean.Skeleton.Tstar
    SFLean.Skeleton.kappaT SFLean.Skeleton.Drho
  ring

theorem thermodynamic_from_public (N : ℕ → ℕ) (L : ℕ → Length) (ρ : ℝ)
    (hN : Tendsto N atTop atTop)
    (hL : Tendsto (fun k => (L k).val) atTop atTop)
    (hρ : Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ)) :
    Thermodynamic N (fun k => (L k).val) ρ := by
  refine ⟨tendsto_natCast_atTop_atTop.comp hN, hL, ?_⟩
  simpa only [SFLean.Skeleton.density, SFLean.Skeleton.Domain.unitSize, mul_one] using hρ

theorem PublicMeaningBridgeStatement_holds :
    SFLean.Full.Torus.PublicMeaningBridgeStatement := by
  intro hheat hwind hpc N L a T hN ha hcfg
  have hallowed := configuration_nonempty hcfg
  have hreg := (hwind N L a ⟨T.val⁻¹, inv_pos.mpr T.property⟩
    ⟨hN, ha, hallowed⟩).1
  have hc2 := (hpc N L.val a T.val hN L.property ha T.property hcfg
    L.property T.property).1
  rw [physical_free_energy_eq] at hc2
  refine ⟨hN, hallowed, ?_, ?_, ?_, ?_, ?_, hc2⟩
  · exact pos_iff_ne_zero.mpr hreg.1
  · exact hreg.2.1
  · exact hreg.2.2.1
  · exact hreg.2.2.2.2
  · intro θ
    have h := hheat N hN L a ha hallowed (SFLean.Full.Operators.axialTwist θ)
      T.val⁻¹ (inv_pos.mpr T.property)
    exact ⟨h.1, h.2.1⟩

theorem PublicAsymptoticBridgeStatement_holds :
    SFLean.Full.Torus.PublicAsymptoticBridgeStatement := by
  intro hmeaning α0 c₀ c₁ he hm a ρ ha hρ hsmall T hT N L hN hNlim hLlim hρlim
  have hseq := thermodynamic_from_public N L ρ hNlim hLlim hρlim
  have hwindow : T.val < Tstar α0 a ρ := by
    simpa only [temperature_threshold_eq] using hT
  have hev := he a ρ ha hρ hsmall T.val T.property hwindow N (fun k => (L k).val) hseq
  have hmain := (hm a ρ ha hρ hsmall T.val T.property hwindow
    N (fun k => (L k).val) hseq).1
  refine ⟨?_, ?_⟩
  · filter_upwards [hev] with k hk
    exact hmeaning (N k) (L k) a T (hN k) ha hk.2.2.1
  · intro b hb
    filter_upwards [hmain b hb] with k hk
    simpa only [response_eq_fluid (N k) (L k) a T (hN k)] using hk

end SFLean.Full.W.LTX087
