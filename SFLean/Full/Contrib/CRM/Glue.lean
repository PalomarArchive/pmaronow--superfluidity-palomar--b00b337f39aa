module

public import SFLean.Full.Contrib.CRM.Cube
public import SFLean.Full.Contrib.CRM.Kernel
public import SFLean.W.CRM.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CRM
open SFLean.Full.Thermal.Energy

theorem normalization_gradient (h : NormalizationGradientStatement) (C0 : ℝ) (hC : 1 ≤ C0)
    (hm : SFLean.Full.Thermal.Energy.CutoffMassStatement C0) :
    ∃ C : ℝ, C0 ≤ C ∧ SFLean.Full.Thermal.Energy.NormalizationGradientStatement C := by
  obtain ⟨c, _hc, hg⟩ := h
  exact ⟨max C0 c, le_max_left _ _, fun g hgeo => hg C0 hC g hgeo (hm g hgeo)⟩

theorem normalized_insertion (h : NormalizedInsertionStatement) (hd : InsertionDomainStatement)
    (C : ℝ) (hC : 1 ≤ C) (hm : SFLean.Full.Thermal.Energy.CutoffMassStatement C)
    (hg : SFLean.Full.Thermal.Energy.NormalizationGradientStatement C) :
    SFLean.Full.Thermal.Energy.NormalizedInsertionStatement C :=
  fun g hgeo => h g hgeo (hd g hgeo) C hC (hm g hgeo) (hg g hgeo)

theorem mass_mono {C0 C : ℝ} (hC : C0 ≤ C)
    (h : SFLean.Full.Thermal.Energy.CutoffMassStatement C0) :
    SFLean.Full.Thermal.Energy.CutoffMassStatement C := by
  intro g hg r w hr hw j k hsmall X hX
  apply h g hg r w hr hw j k _ X hX
  apply le_trans _ hsmall
  have hb : 0 ≤ w.bound := hw.2.2.2.2.1
  have hk : 0 ≤ k := (Nat.cast_nonneg _).trans hX
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hb) hk)
    (pow_nonneg hr.le 3)

theorem minmax_basis (hb : WeakBasisStatement) (p : Parameters) (hp : parametersValid p) :
    ∃ d : ThermalData p.geometry, MinmaxBasisStatement p d := by
  obtain ⟨e, he⟩ := hb p hp hp.1
  refine ⟨⟨e.vector⟩, ?_⟩
  intro j hj hn W hW
  have hm := SFLean.Full.W.THX001.MinmaxIdentificationStatement_holds p e he j hj hn W hW
  obtain ⟨_, _, hon, hspan, hweak⟩ := he j hj hn W hW
  refine ⟨fun k => ?_, fun k => ?_, hon, hspan⟩
  · rw [hm k]; simp
  · rw [hm k]; exact hweak k

theorem heat_summability (hb : WeakBasisStatement) (hh : HeatComparisonStatement)
    (p : Parameters) (hp : parametersValid p) : HeatSummabilityStatement p := by
  obtain ⟨C, _, hC⟩ := hh
  exact SFLean.Full.Fix2.THM1.heatSummability_v2 p hp.1 hp.2.2.2.1
    (minmax_basis hb p hp) ⟨C, hC p hp.1 hp.2.2.2.1⟩

theorem shape_orbital (h : BulkOrbitalStatement) (q : SUPC.Job) (hq : SUPC.ShapeRange q) :
    VolumeOrbitalStatement (energyParameters q) := by
  obtain ⟨g, hg, he⟩ := SUPC.shapeScale_orbital q hq
  exact h (SUPC.region q) (SUPC.region_open q hq) (SUPC.region_bounded q hq)
    (SUPC.region_nonempty q hq) g hg he

theorem numerical_floor (s : SFLean.Full.Challenge.V2.Stiffness.SpatialData)
    (hs : SUPT.BaseSpatial s) (C Cf : ℝ) (hC : 1 ≤ C) (hf : 0 < Cf) :
    ∃ D0 : ℝ, 2 < D0 ∧ ∀ q : SUPC.Job, SUPC.InRange s D0 q →
      (4*C)*q.alpha^3/(density (energyParameters q))^2 ≤ 1/4 ∧
      IncrementTemperatureCondition (energyParameters q) Cf := by
  obtain ⟨D, _, hD⟩ := SFLean.Full.W.THW049.TemperatureThresholdStatement_holds
    s.alpha0 1 Cf (4*C) s.b hs.1.1 (by norm_num) hf (by linarith)
      hs.1.2.2.2.2.2.1 hs.1.2.2.2.2.2.2.1
  refine ⟨max 3 D, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro q hq
  have hp := SFLean.Full.W.CRM.parameters_valid s hs _ q hq
  have hden : D ≤ density (energyParameters q) := by
    rw [SFLean.Full.W.CRM.energy_density q hq.1]
    exact (le_max_right _ _).trans hq.2.2.2.2.2.1
  have hw : temperatureWindow .logarithmic (energyParameters q) s.alpha0 := by
    rw [temperatureWindow, SFLean.Full.W.CRM.energy_density q hq.1]
    exact ⟨lt_of_lt_of_le (by norm_num)
      ((le_max_left _ _).trans hq.2.2.2.2.2.1), hq.2.2.2.2.1⟩
  have hnum := hD (energyParameters q) .logarithmic hp
    ⟨hq.2.2.1, hq.2.2.2.1⟩ hden hw
  exact ⟨hnum.2.2.2.2, hnum.2.2.2.1⟩

end SFLean.Full.Contrib.CRM
