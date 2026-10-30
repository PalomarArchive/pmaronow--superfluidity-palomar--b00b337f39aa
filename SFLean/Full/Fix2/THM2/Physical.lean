module

public import SFLean.Full.Thermal.Slab.Assembly

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Fix2.THM2
open SFLean.Full.Thermal.Slab SFLean.Full.Defs.Paths

/-- The reference density and radius stay fixed when the sector changes. -/
def referenceRange (s : Spatial) (D0 : ℝ) (q : Parameters) : Prop :=
  (∃ F : Family, familyGeometry F q.geometry) ∧ 0 < q.N ∧ alphaWindow s q ∧
    0 < q.T ∧ temperatureWindow s q ∧ D0 ≤ density q

theorem referenceRange_mono (s : Spatial) {D D' : ℝ} (h : D ≤ D')
    (q : Parameters) (hq : referenceRange s D' q) : referenceRange s D q :=
  ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, h.trans hq.2.2.2.2.2⟩

theorem supplyPoint_referenceRange (s : Spatial) (F : Family) (t D : ℝ)
    (q : Parameters) (hq : supplyPoint s F t D q) : referenceRange s D q :=
  ⟨⟨F, hq.1⟩, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
    hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1⟩

def CanonicalPositivityStatementV2 (s : Spatial) : Prop :=
  spatialRanges s → ∃ D0 : ℝ, 2 < D0 ∧ ∀ q, referenceRange s D0 q →
    (allowed q.geometry q.N (radius q)).Nonempty ∧ CanonicalPositivityStatement q

def RemovalStatementV2 (s : Spatial) : Prop :=
  spatialRanges s → ∃ Cinc D0 : ℝ, 0 ≤ Cinc ∧ 2 < D0 ∧
    ∀ q, referenceRange s D0 q → CanonicalPositivityStatement q ∧
      ∀ C : ℝ, Cinc ≤ C → RemovalStatement q C

def FieldDensityStatementV2 (s : Spatial) : Prop :=
  spatialRanges s → ∃ Cden D0 : ℝ, 0 < Cden ∧ 2 < D0 ∧
    ∀ q, referenceRange s D0 q → CanonicalPositivityStatement q ∧
      ∀ C : ℝ, Cden ≤ C → FieldDensityStatement q C

def referenceThermalBounds (s : Spatial) (Cinc Cden D0 : ℝ) : Prop :=
  ∀ q, referenceRange s D0 q → CanonicalPositivityStatement q ∧
    FieldDensityStatement q Cden ∧ RemovalStatement q Cinc

def ThermalInputsStatementV2 (s : Spatial) (k : KernelConstants)
    (Cinc Cden C : ℝ) : Prop :=
  0 ≤ Cinc → 0 < Cden → Cinc*(2*s.alpha0)+1 ≤ k.m0/4 →
  100000000*Cden ≤ C → ∀ q, CanonicalPositivityStatement q →
    FieldDensityStatement q Cden → RemovalStatement q Cinc → ThermalInputsStatement s k C q

theorem fieldDensity_mono (q : Parameters) {C C' : ℝ} (hD : 0 ≤ density q)
    (hC : C ≤ C') (h : FieldDensityStatement q C) : FieldDensityStatement q C' := by
  intro J hJ W hW A hA
  apply (h J hJ W hW A hA).trans
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hD) (Nat.cast_nonneg _)

def PositivePartitionStatementV2 (q : Parameters) : Prop :=
  geometricRanges q.geometry → 0 < q.T → 0 < radius q →
    (allowed q.geometry q.N (radius q)).Nonempty → PositivePartitionStatement q

def OperatorPartitionIdentificationStatementV2 (q : Parameters) : Prop :=
  geometricRanges q.geometry → 0 < radius q → OperatorPartitionIdentificationStatement q

def FieldPartitionIdentificationStatementV2 (q : Parameters) : Prop :=
  geometricRanges q.geometry → 0 < radius q → FieldPartitionIdentificationStatement q

theorem fieldPartition_zero (q : Parameters) (J : ℕ) :
    fieldPartition q J (fun _ => 0) = partitionAt q.geometry J (radius q) (beta q) := by
  simp [fieldPartition, partitionAt, symmetricKernel, fieldKernel, timePotential,
    labelledKernel]
  rw [lintegral_const_mul']
  simp [Nat.factorial_ne_zero]

theorem canonicalPositivity_partition (q : Parameters) (h : CanonicalPositivityStatement q) :
    PositivePartitionStatement q := by
  have hW : boundedField q.geometry (fun _ => 0) := by
    refine ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    cases q.geometry <;> simp
  simpa [fieldPartition_zero, PositivePartitionStatement, Thermal.Slab.partition]
    using h q.N le_rfl (fun _ => 0) hW

theorem density_nonneg (q : Parameters) : 0 ≤ density q := by
  have hV : 0 ≤ physicalVolume q.geometry := by
    cases hg : q.geometry with
    | torus L => exact (pow_pos L.property 3).le
    | container U => exact ENNReal.toReal_nonneg
  exact div_nonneg (Nat.cast_nonneg _) hV

theorem thermalInputsV2 (s : Spatial) (k : KernelConstants) (Cinc Cden C : ℝ) :
    ThermalInputsStatementV2 s k Cinc Cden C := by
  intro hinc hden hgap hC q hZ hd hr
  refine ⟨hZ, fieldDensity_mono q (density_nonneg q) (by linarith) hd,
    Cinc, hinc, hgap, hr⟩

theorem selectGapBase (s : Spatial) (Cinc : ℝ) :
    ∃ m0 : ℝ, 2 ≤ m0 ∧ Cinc*(2*s.alpha0)+1 ≤ m0/4 := by
  refine ⟨max 2 (4*(Cinc*(2*s.alpha0)+1)), le_max_left _ _, ?_⟩
  have h := le_max_right (2 : ℝ) (4*(Cinc*(2*s.alpha0)+1))
  linarith

theorem referenceThermalSelectionV2 (s : Spatial) (hs : spatialRanges s)
    (hr : RemovalStatementV2 s) (hd : FieldDensityStatementV2 s) :
    ∃ Cinc Cden D0 : ℝ, 0 ≤ Cinc ∧ 0 < Cden ∧ 2 < D0 ∧
      referenceThermalBounds s Cinc Cden D0 := by
  obtain ⟨Ci, Di, hi, hDi, hri⟩ := hr hs
  obtain ⟨Cd, Dd, hd, hDd, hrd⟩ := hd hs
  refine ⟨Ci, Cd, max Di Dd, hi, hd, lt_of_lt_of_le hDi (le_max_left _ _), ?_⟩
  intro q hq
  obtain ⟨hZ, hrq⟩ := hri q (referenceRange_mono s (le_max_left _ _) q hq)
  obtain ⟨_, hdq⟩ := hrd q (referenceRange_mono s (le_max_right _ _) q hq)
  exact ⟨hZ, hdq Cd le_rfl, hrq Ci le_rfl⟩

def thermalSupplyAt (s : Spatial) (k : KernelConstants) (C : ℝ) : Prop :=
  ∃ D0 : ℝ, 2 < D0 ∧ ∀ q, referenceRange s D0 q → ThermalInputsStatement s k C q

theorem thermalSupplyV2 (s : Spatial) (k : KernelConstants) (Cinc Cden C D0 : ℝ)
    (hi : 0 ≤ Cinc) (hd : 0 < Cden) (hD : 2 < D0)
    (hgap : Cinc*(2*s.alpha0)+1 ≤ k.m0/4) (hC : 100000000*Cden ≤ C)
    (hb : referenceThermalBounds s Cinc Cden D0) : thermalSupplyAt s k C := by
  refine ⟨D0, hD, ?_⟩
  intro q hq
  obtain ⟨hZ, hden, hr⟩ := hb q hq
  exact thermalInputsV2 s k Cinc Cden C hi hd hgap hC q hZ hden hr

end SFLean.Full.Fix2.THM2
