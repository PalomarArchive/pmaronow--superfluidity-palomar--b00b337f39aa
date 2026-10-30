module

public import SFLean.Full.Thermal.Energy.Temperature

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.THM1
open SFLean.Full.Thermal.Energy

/-- A basis is selected after the bounded physical geometry has been supplied. -/
def WeakEigenbasisStatementV2 (p : Parameters) : Prop :=
  geometryValid p.geometry → ∃ e : SpectralWitness p.geometry, WeakEigenbasisStatement p e

def HeatComparisonStatementV2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : Parameters,
    geometryValid p.geometry → 0 < p.T → HeatComparisonStatement p C

def WeightedHeatMomentStatementV2 (p : Parameters) (e : SpectralWitness p.geometry) : Prop :=
  geometryValid p.geometry → 0 < p.T → WeakEigenbasisStatement p e →
    WeightedHeatMomentStatement p e

def OneParticleHeatStatementV2 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ OneParticleHeatStatement a C

def IdealGrandTraceStatementV2 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ IdealGrandTraceStatement a C

def KineticEntropyStatementV2 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ KineticEntropyStatement a C

def EntropyPerParticleStatementV2 (p : Parameters) : Prop :=
  geometryValid p.geometry → EntropyPerParticleStatement p

/-- The only vacuum jet used with positive weight has norm one and zero energy. -/
def VacuumNormalizationStatementV2 (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∀ W, boundedField W → (d.eigenjet 0 W 0) ∈ formDomain p.geometry (radius p) 0 univ true ∧
    ‖(d.eigenjet 0 W 0).1‖ = 1 ∧ kinetic (d.eigenjet 0 W 0) = 0

def MinmaxBasisStatementV2 (p : Parameters) : Prop :=
  geometryValid p.geometry → ∃ d : ThermalData p.geometry,
    MinmaxBasisStatement p d ∧ VacuumNormalizationStatementV2 p d

/-- The comparison and finite-level inputs are explicit prerequisites of this adapter. -/
def HeatSummabilityStatementV2 (p : Parameters) : Prop :=
  geometryValid p.geometry → 0 < p.T →
    (∃ d : ThermalData p.geometry, MinmaxBasisStatement p d) →
    (∃ C : ℝ, HeatComparisonStatement p C) → HeatSummabilityStatement p

def WeightedMinmaxHeatStatementV2 (p : Parameters) : Prop :=
  ∀ j, 0 < j → nonzeroSector p.geometry (radius p) j → ∀ W, boundedField W →
    Summable (fun k => (heatWeight p.T (spectralLevel p.geometry (radius p) j W k)).toReal *
      |(spectralLevel p.geometry (radius p) j W k).toReal|)

def GibbsStateStatementV2 (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  parametersValid p → MinmaxBasisStatement p d → VacuumNormalizationStatementV2 p d →
    HeatSummabilityStatement p → WeightedMinmaxHeatStatementV2 p → GibbsStateStatement p d

def GibbsEqualityStatementV2 (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  parametersValid p → MinmaxBasisStatement p d → VacuumNormalizationStatementV2 p d →
    GibbsEqualityStatement p d

def TorusGlobalKineticStatementV2 (p : Parameters) : Prop :=
  parametersValid p → 1 ≤ p.alpha → TorusGlobalKineticStatement p

def ContainerGlobalKineticStatementV2 (p : Parameters) : Prop :=
  parametersValid p → 1 ≤ p.alpha → ContainerGlobalKineticStatement p

/-- This is evidence about one selected datum, rather than a property of every raw record. -/
def GibbsCertificationStatementV2 (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  MinmaxBasisStatement p d ∧ VacuumNormalizationStatementV2 p d ∧
    GibbsStateStatement p d ∧ GibbsEqualityStatement p d ∧
    nonzeroSector p.geometry (radius p) p.N

theorem heatWeight_zero_temperature_v2 (E : ℝ) : heatWeight 0 (E : EReal) = 1 := by
  simp [heatWeight]

theorem heatSummability_v2 (p : Parameters) : HeatSummabilityStatementV2 p := by
  intro _ _ hb hc j hn W hW
  obtain ⟨d, hd⟩ := hb
  obtain ⟨C, hC⟩ := hc
  obtain ⟨M, hM, hWM⟩ := hW.2
  have hbound := hC j W M hW (fun x => (hWM x).2) hM
  refine ⟨?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound⟩
  by_cases hj : j = 0
  · subst j
    simp [partition]
  · have he := (hd j (Nat.pos_of_ne_zero hj) hn W hW).1 0
    have hweight : heatWeight p.T (spectralLevel p.geometry (radius p) j W 0) ≠ 0 := by
      simp [heatWeight, he.1, he.2, Real.exp_pos]
    have hle : heatWeight p.T (spectralLevel p.geometry (radius p) j W 0) ≤ partition p j W := by
      simp only [partition, ite_eq_right hj]
      exact ENNReal.le_tsum (f := fun k => heatWeight p.T
        (spectralLevel p.geometry (radius p) j W k)) 0
    exact ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hweight) hle)

theorem globalKinetic_from_geometries_v2 (p : Parameters) (hp : parametersValid p)
    (ha : 1 ≤ p.alpha) (ht : TorusGlobalKineticStatementV2 p)
    (hc : ContainerGlobalKineticStatementV2 p) : GlobalKineticStatement p :=
  globalKinetic_from_geometries p (ht hp ha) (hc hp ha)

theorem rawLower_from_kinetic_entropy_v2 (p : Parameters) (hp : parametersValid p)
    (hm : GeometryMeasureStatement p.geometry) (hk : GlobalKineticStatement p)
    (he : KineticEntropyStatementV2) : ∃ C : ℝ, 0 < C ∧ RawLowerStatement p C := by
  obtain ⟨C, hC, hentropy⟩ := he (1/2) (by norm_num)
  exact ⟨C, hC, rawLower_from_kinetic_entropy p C hp hm hk hentropy⟩

end SFLean.Full.Fix2.THM1
