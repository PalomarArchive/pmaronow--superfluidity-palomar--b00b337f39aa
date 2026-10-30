module

public import SFLean.W.ACAL17.OneParticleHeat
public import SFLean.W.ACAL36.HalfKernel
public import SFLean.W.AMM18.NativeInjective
public import SFLean.Full.Contrib.AMM20.NativeJets
public import SFLean.Full.Contrib.AFD12.TraceNodes
public import SFLean.W.AFD3301.PairMoment
public import SFLean.Full.Contrib.AFD34.Marginal
public import SFLean.W.THW023.StateLaw

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SFLean.Full.W.CLOSET
open SFLean.Full.Contrib SFLean.Full.Thermal.Energy

theorem LocalHeatStatement_of_oneParticle (h : ACAL.OneParticleHeatStatement) :
    AFD12.LocalHeatStatement := h (1/3) (by norm_num)

theorem DoubledTemperatureTraceStatement_of_heat (h : ACAL.HeatComparisonStatement) :
    ACAL36.DoubledTemperatureTraceStatement := by
  obtain ⟨C, _, hh⟩ := h
  intro p hp _
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hh {p with T := 2*p.T} hp.1 (by dsimp; linarith [hp.2.2.2.1])
      p.N (fun _ => 0) 0 zeroField_bounded (fun _ => le_rfl) le_rfl)

theorem NativeCoreInjectivityStatement_holds : AMM20.NativeCoreInjectivityStatement := by
  intro a ha σ
  exact AMM18.native_core_scalar_injective a.pathJob ha.2.2 (SUPT.length a.q) rfl σ

theorem InsideObservableStatement_holds : AFD34.InsideObservableStatement := by
  intro q hp J O m σ l hm hσ hk hl hv j hj f hf hb
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0)
  have hρ := (hv.2.2 j hj).1
  have hiρ := ((THW023.StateLawStatement_holds _ _ _ _ _ hρ).2 f hf ⟨C, hC⟩).1
  have hiC := ((THW023.StateLawStatement_holds _ _ _ _ _ hρ).2
    (fun _ => C) measurable_const ⟨C, fun _ => (abs_of_nonneg hC0).le⟩).1
  have hmask := THW072.sectorFactor_sq_le_one (J := J) hm j.val
  have hmmeas := (THW072.sectorFactor_continuous (J := J) hm j.val).measurable.pow_const 2
  have hiσ := ((THW023.StateLawStatement_holds _ _ _ _ _ hσ).2
    (fun X => Thermal.Spatial.sectorFactor m j.val X ^ 2 *
      f (Contrib.AFD3301.initialConfig j X))
    (hmmeas.mul (hf.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)))
    ⟨C, fun X => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hC _) (sq_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_right (hmask X) hC0)⟩).1
  have hiMask := ((THW023.StateLawStatement_holds _ _ _ _ _ hσ).2
    (fun X => Thermal.Spatial.sectorFactor m j.val X ^ 2) hmmeas
    ⟨1, fun X => by rw [abs_of_nonneg (sq_nonneg _)]; exact hmask X⟩).1
  have hpos := AFD3301.ColorInsidePositionLawStatement_holds
    (AFD.energy q) hp J O m σ l hm hσ hk hl hv j (fun X => f X+C) (2*C)
    (by positivity) (hf.add measurable_const) (fun X => by
      have hx := abs_le.mp (hC X)
      constructor <;> linarith)
  have hconst := AFD3301.ColorInsidePositionLawStatement_holds
    (AFD.energy q) hp J O m σ l hm hσ hk hl hv j (fun _ => C) C
    hC0 measurable_const (fun _ => ⟨hC0, le_rfl⟩)
  have hsplitρ : expect (l.inside j) (fun X => f X+C) =
      expect (l.inside j) f + expect (l.inside j) (fun _ => C) :=
    integral_add hiρ hiC
  have hsplitσ : expect σ (fun X => Thermal.Spatial.sectorFactor m j.val X ^ 2 *
      (f (Contrib.AFD3301.initialConfig j X)+C)) =
      expect σ (fun X => Thermal.Spatial.sectorFactor m j.val X ^ 2 *
        f (Contrib.AFD3301.initialConfig j X)) +
      expect σ (fun X => Thermal.Spatial.sectorFactor m j.val X ^ 2 * C) := by
    simp_rw [mul_add]
    exact integral_add hiσ (hiMask.mul_const C)
  rw [hsplitρ, hsplitσ] at hpos
  change l.weight j * expect (l.inside j) f = (J.choose j.val : ℝ) *
    expect σ (fun X => Thermal.Spatial.sectorFactor m j.val X ^ 2 *
      f (Contrib.AFD3301.initialConfig j X))
  nlinarith only [hpos, hconst]

end SFLean.Full.W.CLOSET
