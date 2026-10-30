module

public import SFLean.Full.Fix2.LTOR.UpstreamContracts
public import Mathlib.MeasureTheory.Measure.Map

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO040
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem jointBound_from_spec
    (hevents : SpecCertificateAgreementStatement)
    (hmarginal : SpecSlabMarginalStatement)
    (s : SFLean.Full.Challenge.Stiffness.SpatialData)
    (hn : SFLean.Full.Challenge.Stiffness.NumericalLocalConditions s)
    (p : SlabParams) (hsc : p.sc = spatialFromSpec s)
    (hK : 100 ≤ p.K.val) (hN : 0 < p.N) (hD : 2 < D p)
    (hα : p.α ∈ Icc (p.sc.α0 / 2) (2 * p.sc.α0))
    (htime : 2 * p.t.val < p.β.val)
    (htemp : p.β.val⁻¹ ≤ p.sc.α0 / (16 * Real.log (D p)))
    (b H D0 : ℝ) (hD0 : D0 ≤ D p)
    (hjoint : SFLean.Full.Challenge.Stiffness.TorusJointAt s b H p.t D0) :
    jointBound p H b := by
  let T : SFLean.Full.Challenge.Stiffness.Operators.Temperature :=
    ⟨p.β.val⁻¹, inv_pos.mpr p.β.property⟩
  have hT : T.val ≤ (s.alpha0 / 16) / Real.log (D p) := by
    change p.β.val⁻¹ ≤ _
    simpa only [hsc, spatialFromSpec, div_div] using htemp
  have hβ : SFLean.Full.Challenge.Stiffness.betaOf T = p.β := by
    apply Subtype.ext
    exact inv_inv p.β.val
  have hαspec : s.alpha0 / 2 ≤ p.α ∧ p.α ≤ 2 * s.alpha0 := by
    simpa only [hsc, spatialFromSpec, mem_Icc] using hα
  have htimeT : 2 * p.t.val < T.val⁻¹ := by
    simpa only [T, inv_inv] using htime
  intro A
  have hj := hjoint p.K.val p.K.property hK p.N hN p.α
    hαspec.1 hαspec.2 T hT hD0 htimeT A
  change SFLean.Full.Challenge.Stiffness.torusSlab p.N (side p) (r p)
    (SFLean.Full.Challenge.Stiffness.betaOf T) p.t htimeT
    {x | ∀ v ∈ A, ¬ SFLean.Full.Challenge.Stiffness.Thermal.certificate (side p)
      (SFLean.Full.Challenge.Stiffness.localParameters s H (D p) p.α p.t.val) v x} ≤
    ENNReal.ofReal (b ^ A.card) at hj
  simp only [hβ] at hj
  have hevent : {x : SlabSample p | ∀ v ∈ A, ¬ certificate p H v x} =
      (fun x : SlabSample p => x.2.2) ⁻¹'
        {x | ∀ v ∈ A, ¬ SFLean.Full.Challenge.Stiffness.Thermal.certificate (side p)
          (SFLean.Full.Challenge.Stiffness.localParameters s H (D p) p.α p.t.val) v x} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage]
    exact forall_congr' (fun v => forall_congr' (fun _ =>
      not_congr (hevents s hn p hsc hK hD hα H v x)))
  rw [hevent]
  exact (Measure.le_map_apply (measurable_snd.snd.aemeasurable) _).trans
    (by simpa only [hmarginal p htime] using hj)

theorem raw_spec_supply_bridge : SpecSupplyBridgeStatement := by
  intro hevents hmarginal s hn hs b hb
  obtain ⟨H, hH, tbar, htbar, htbar1, htimes⟩ := hs b hb.1 hb.2
  refine ⟨H, hH, tbar, ⟨htbar, htbar1⟩, ?_⟩
  intro t ht
  let td : Duration := ⟨t, ht.1⟩
  obtain ⟨D0, hD0, hjoint⟩ := htimes td ht.2
  refine ⟨D0, hD0, ?_⟩
  intro p hsc hK hN hD hD0p htp hα htime htemp
  have htd : td = p.t := by
    apply Subtype.ext
    exact htp.symm
  rw [htd] at hjoint
  apply jointBound_from_spec hevents hmarginal s hn p hsc hK hN hD
    (by simpa only [hsc] using hα) htime
    (by simpa only [hsc] using htemp) b H D0 hD0p hjoint

theorem SpecSupplyBridgeStatementV2_holds :
    SFLean.Full.Fix2.LTOR.SpecSupplyBridgeStatementV2 :=
  SFLean.Full.Fix2.LTOR.spec_supply_bridge_v2 raw_spec_supply_bridge

end SFLean.Full.W.F2LTO040
