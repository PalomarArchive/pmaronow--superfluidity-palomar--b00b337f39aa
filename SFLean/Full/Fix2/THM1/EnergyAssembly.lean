module

public import SFLean.Full.Fix2.THM1.Close

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.THM1
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def RawEnergyNodesAtStatementV2 (Cins Cf C Ccut : ℝ) : Prop :=
  ∀ p : Parameters, insertionRegimeV2 p Ccut →
    ∃ d : ThermalData p.geometry,
      MinmaxBasisStatement p d ∧ VacuumNormalizationStatementV2 p d ∧
      NonzeroSectorsStatement p ∧ GibbsStateStatement p d ∧ GibbsEqualityStatement p d ∧
      GibbsVariationStatement p ∧ EntropyPerParticleStatementV2 p ∧
      GeometryMeasureStatement p.geometry ∧ GlobalKineticStatement p ∧
      KineticEntropyStatement (1/2) C ∧ InsertionPartitionStatement p Cins Cf

/-- All four constants and their common insertion certificate precede the physical parameters. -/
def RawEnergyNodeFamilyStatementV2 : Prop :=
  ∃ Cins Cf C Ccut : ℝ, 0 < Cins ∧ 0 < Cf ∧ 0 < C ∧ 0 < Ccut ∧
    InsertionConstantsAtStatementV2 (Ccut/4) ∧ RawEnergyNodesAtStatementV2 Cins Cf C Ccut

def RawEnergyFamilyAtStatementV2 (Cins Cf C Ccut : ℝ) : Prop :=
  ∀ p : Parameters, insertionRegimeV2 p Ccut →
    ∃ d : ThermalData p.geometry,
      MinmaxBasisStatement p d ∧ VacuumNormalizationStatementV2 p d ∧
      NonzeroSectorsStatement p ∧ GibbsStateStatement p d ∧ GibbsEqualityStatement p d ∧
      GibbsVariationStatement p ∧ EntropyPerParticleStatementV2 p ∧
      RawLowerStatement p C ∧ RawIncrementStatement p Cins Cf

theorem rawEnergyFamily_assembly_v2 (Cins Cf C Ccut : ℝ)
    (h : RawEnergyNodesAtStatementV2 Cins Cf C Ccut) :
    RawEnergyFamilyAtStatementV2 Cins Cf C Ccut := by
  intro p hp
  obtain ⟨d, hs, h0, hn, hg, heq, hv, he, hm, hk, hent, hi⟩ := h p hp
  exact ⟨d, hs, h0, hn, hg, heq, hv, he,
    rawLower_from_kinetic_entropy p C hp.1 hm hk hent,
    rawIncrement_from_partition p Cins Cf hp.1.2.2.2.1 hi⟩

theorem rawEnergyFamily_forget_v2 (Cins Cf C Ccut : ℝ) (hcut : 0 < Ccut)
    (h : RawEnergyFamilyAtStatementV2 Cins Cf C Ccut) : RawEnergyFamilyStatement Cins Cf C Ccut := by
  intro p hp ha hsmall horb
  obtain ⟨d, hs, _, hn, hg, heq, hv, he, hl, hi⟩ := h p ⟨hp, ha, hcut, hsmall, horb⟩
  exact ⟨d, hs, hn, hg, heq, hv, he hp.1, hl, hi⟩

theorem rawEnergyConstants_assembly_v2 (h : RawEnergyNodeFamilyStatementV2) :
    RawEnergyConstantsStatement := by
  obtain ⟨Cins, Cf, C, Ccut, hi, hf, hc, hcut, _, hn⟩ := h
  exact ⟨Cins, Cf, C, Ccut, hi, hf, hc, hcut,
    rawEnergyFamily_forget_v2 Cins Cf C Ccut hcut (rawEnergyFamily_assembly_v2 Cins Cf C Ccut hn)⟩

theorem freeEnergy_lower_from_raw_v2 (p : Parameters) (d : ThermalData p.geometry)
    (C : ℝ) (hd : GibbsCertificationStatementV2 p d) (hr : RawLowerStatement p C) :
    rawLower p C ≤ freeEnergy p p.N (fun _ => 0) := by
  have hs := hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) zeroField_bounded
  have hh := hr (gibbs p d p.N (fun _ => 0)) hs.2.1 hs.2.2.1
  rw [hd.2.2.2.1 p.N (fun _ => 0) zeroField_bounded hs] at hh
  exact hh.2

theorem perParticle_from_entropy_v2 (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p) (hd : GibbsCertificationStatementV2 p d)
    (hn : NonzeroSectorsStatement p) (hv : GibbsVariationStatement p)
    (hm : EntropyPerParticleStatementV2 p) : PerParticleStatement p :=
  perParticle_from_entropy p d hp hn hd.2.2.1 hd.2.2.2.1 hv (hm hp.1)

theorem energy_assembly_v2 (p : Parameters) (d : ThermalData p.geometry)
    (c C Cins Cf : ℝ) (hp : parametersValid p) (ha : 1 ≤ p.alpha)
    (hd : GibbsCertificationStatementV2 p d) (hn : NonzeroSectorsStatement p)
    (hv : GibbsVariationStatement p) (he : EntropyPerParticleStatementV2 p)
    (hl : RawLowerStatement p C) (habsorb : c*p.alpha*(p.N : ℝ) ≤ rawLower p C)
    (hi : RawIncrementStatement p Cins Cf) (ht : IncrementTemperatureCondition p Cf) :
    EnergyTargetStatement p c (Cins+5/4) :=
  energy_assembly p d c C Cins Cf hp ha hn hd.2.2.1 hd.2.2.2.1 hv (he hp.1) hl habsorb hi ht

theorem uniformEnergy_assembly_v2 (alpha0 Cins Cf C Ccut b : ℝ)
    (ha : 2 ≤ alpha0) (hC : 0 < C) (hf : 0 < Cf) (hcut : 0 < Ccut)
    (hb : 0 < b) (hb1 : b < 1) (ht : TemperatureThresholdStatement alpha0 C Cf Ccut b)
    (hr : RawEnergyFamilyAtStatementV2 Cins Cf C Ccut) : UniformEnergyStatement alpha0 Cins :=
  uniformEnergy_assembly alpha0 Cins Cf C Ccut b ha hC hf hcut hb hb1 ht
    (rawEnergyFamily_forget_v2 Cins Cf C Ccut hcut hr)

theorem vacuumNormalization_from_gibbs_v2 (p : Parameters) (d : ThermalData p.geometry)
    (hn : nonzeroSector p.geometry (radius p) 0) (hg : GibbsStateStatement p d) :
    VacuumNormalizationStatementV2 p d := by
  intro W hW
  have hs := (hg 0 hn W hW).2.1
  have hh := hs.2.2.1 0 (by simp [gibbs])
  exact ⟨hh.1, hh.2, by simp [kinetic, Direction]⟩

theorem certification_from_energy_v2 (p : Parameters) (d : ThermalData p.geometry)
    (c Cinc : ℝ) (he : EnergyTargetStatement p c Cinc) (hs : MinmaxBasisStatement p d)
    (hg : GibbsStateStatement p d) (heq : GibbsEqualityStatement p d) :
    GibbsCertificationStatementV2 p d :=
  ⟨hs, vacuumNormalization_from_gibbs_v2 p d (he.1 0 (by omega)).1 hg,
    hg, heq, (he.1 p.N (by omega)).1⟩

end SFLean.Full.Fix2.THM1
