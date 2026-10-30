module

public import SFLean.Full.Contrib.ARM.Insertion
public import SFLean.W.THX001.Minmax
public import SFLean.W.THW049.Temperature

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.ARM
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.SUPT
open SFLean.Full.Challenge.V2.Stiffness

theorem energy_density (q : Job) :
    SFLean.Full.Thermal.Energy.density (energyParameters q) = density q := rfl

theorem native_radius (q : Job) :
    SFLean.Full.Thermal.Slab.radius (native q) = radius (energyParameters q) := rfl

theorem parameters_valid (s : SpatialData) (hs : BaseSpatial s) (D0 : ℝ)
    (q : Job) (hq : InRange s D0 q) : parametersValid (energyParameters q) := by
  apply parametersValid_of_geometry
  · exact ⟨⟨q.K.val, hq.1, rfl⟩, pow_pos (length q).property 3⟩
  · exact hq.2.1
  · change 0 < q.alpha
    have ha : 2 ≤ s.alpha0 := hs.1.1
    linarith [hq.2.2.1]
  · exact q.T.property

theorem alpha_one (s : SpatialData) (hs : BaseSpatial s) (D0 : ℝ)
    (q : Job) (hq : InRange s D0 q) : 1 ≤ q.alpha := by
  have ha : 2 ≤ s.alpha0 := hs.1.1
  linarith [hq.2.2.1]

theorem mass_mono {C0 C : ℝ} (hC : C0 ≤ C) (h : TorusMassAt C0) : TorusMassAt C := by
  intro L hL r w hr hw j k hsmall X hX
  apply h L hL r w hr hw j k _ X hX
  apply le_trans _ hsmall
  have hb : 0 ≤ w.bound := hw.2.2.2.2.1
  have hk : 0 ≤ k := (Nat.cast_nonneg _).trans hX
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hb) hk)
    (pow_nonneg hr.le 3)

theorem minmax_basis (hb : TorusWeakBasisStatement) (q : Job)
    (hp : parametersValid (energyParameters q)) :
    ∃ d : ThermalData (energyParameters q).geometry,
      MinmaxBasisStatement (energyParameters q) d := by
  obtain ⟨e, he⟩ := hb q hp hp.1
  refine ⟨⟨e.vector⟩, ?_⟩
  intro j hj hn W hW
  have hm := SFLean.Full.W.THX001.MinmaxIdentificationStatement_holds
    (energyParameters q) e he j hj hn W hW
  obtain ⟨_, _, hon, hspan, hweak⟩ := he j hj hn W hW
  refine ⟨fun k => ?_, fun k => ?_, hon, hspan⟩
  · rw [hm k]
    simp
  · rw [hm k]
    exact hweak k

theorem heat_summability (hb : TorusWeakBasisStatement) (hh : TorusHeatComparisonStatement)
    (q : Job) (hp : parametersValid (energyParameters q)) :
    HeatSummabilityStatement (energyParameters q) := by
  obtain ⟨C, _, hC⟩ := hh
  exact SFLean.Full.Fix2.THM1.heatSummability_v2 (energyParameters q) hp.1 hp.2.2.2.1
    (minmax_basis hb q hp) ⟨C, hC q hp⟩

theorem numerical_floor (s : SpatialData) (hs : BaseSpatial s) (C Cf : ℝ)
    (hC : 1 ≤ C) (hf : 0 < Cf) :
    ∃ D0 : ℝ, 2 < D0 ∧ ∀ q : Job, InRange s D0 q →
      (4*C)*q.alpha^3/(density q)^2 ≤ 1/4 ∧
      IncrementTemperatureCondition (energyParameters q) Cf := by
  have hcut : 0 < 4*C := by linarith
  obtain ⟨D, _, hD⟩ := SFLean.Full.W.THW049.TemperatureThresholdStatement_holds
    s.alpha0 1 Cf (4*C) s.b hs.1.1 (by norm_num) hf hcut hs.1.2.2.2.2.2.1 hs.1.2.2.2.2.2.2.1
  refine ⟨max 3 D, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro q hq
  have hp := parameters_valid s hs _ q hq
  have hden : D ≤ SFLean.Full.Thermal.Energy.density (energyParameters q) :=
    (le_max_right _ _).trans hq.2.2.2.2.2.1
  have hw : temperatureWindow .logarithmic (energyParameters q) s.alpha0 :=
    ⟨lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hq.2.2.2.2.2.1), hq.2.2.2.2.1⟩
  have h := hD (energyParameters q) .logarithmic hp
    ⟨hq.2.2.1, hq.2.2.2.1⟩ hden hw
  exact ⟨h.2.2.2.2, h.2.2.2.1⟩

theorem fourier_frames (hlow : LowModesStatement) (hmaps : PlaneWaveMapsStatement)
    (hbound : PlaneWaveBoundStatement) (henergy : FrameEnergyStatement)
    (C : ℝ) (hC : 1 ≤ C) (hins : TorusInsertionAt C) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ q : Job, parametersValid (energyParameters q) → 1 ≤ q.alpha →
      (4*C)*q.alpha^3/(density q)^2 ≤ 1/4 →
      SFLean.Full.Fix2.THM1.FourierFrameAtStatementV2 (energyParameters q) (5*C) Cf := by
  obtain ⟨c, hc, hm⟩ := hlow
  refine ⟨16/c, by positivity, ?_⟩
  intro q hp ha hsmall
  have hV : 0 < size (energyParameters q).geometry := hp.1.2
  refine ⟨by positivity, SFLean.Full.W.THW051.torusOrbital (length q),
    SFLean.Full.W.THW051.torusOrbital_valid (length q), ?_, by norm_num
      [SFLean.Full.W.THW051.torusOrbital], ?_⟩
  · change (size (.torus (length q)))⁻¹ ≤ 2/size (.torus (length q))
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hV.le
  · intro j hj hmax
    obtain ⟨modes, hlat, hcount⟩ := hm (length q) hp.1
    obtain ⟨f, hfm, hf⟩ := hmaps q hp j hj modes hlat
    have hlatf : SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2
        (energyParameters q).geometry f.frequencies := hfm ▸ hlat
    refine ⟨f, 16, by norm_num, ?_, hlatf, hf, hbound q hp j hj f hlatf hf,
      henergy q hp ha C hC hins hsmall j hj hmax f hlatf hf⟩
    rw [hfm]
    convert hcount using 1
    dsimp [energyParameters]
    field_simp

end SFLean.Full.Contrib.ARM
