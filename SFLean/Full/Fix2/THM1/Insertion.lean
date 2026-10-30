module

public import SFLean.Full.Fix2.THM1.Kernels

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.THM1
open SFLean.Full.Thermal.Energy

def InsertionConstantsAtStatementV2 (C : ℝ) : Prop :=
  1 ≤ C ∧ CutoffMassStatement C ∧ NormalizationGradientStatement C ∧ NormalizedInsertionStatement C

def CutoffMassStatementV2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ CutoffMassStatement C

def NormalizationGradientStatementV2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ CutoffMassStatement C ∧ NormalizationGradientStatement C

def NormalizedInsertionStatementV2 : Prop :=
  ∃ C : ℝ, InsertionConstantsAtStatementV2 C

def insertionRegimeV2 (p : Parameters) (Ccut : ℝ) : Prop :=
  parametersValid p ∧ 1 ≤ p.alpha ∧ 0 < Ccut ∧
    Ccut*p.alpha^3/(density p)^2 ≤ 1/4 ∧ VolumeOrbitalStatement p

def NonzeroSectorsStatementV2 (p : Parameters) (Ccut : ℝ) : Prop :=
  insertionRegimeV2 p Ccut → InsertionConstantsAtStatementV2 (Ccut/4) →
    RmsSymmetrizationStatement → NonzeroSectorsStatement p

/-- The same low lattice controls the Fourier phase and the mode count. -/
def LowModeLatticeStatementV2 (g : Geometry) (modes : Finset Point) : Prop :=
  ∃ l : ℝ, 0 < l ∧
    (match g with
    | .torus L => l = L.val
    | .container U => ∃ c : Point, U ⊆ cube c l) ∧
    ∀ k ∈ modes, (∑ c : Fin 3, (k c)^2) ≤ 1 ∧
      ∃ n : Fin 3 → ℤ, ∀ c, k c = 2*Real.pi*(n c : ℝ)/l

def FrameEnergyStatementV2 (p : Parameters) (j : ℕ) (f : FrameData p.geometry j)
    (w : Orbital) (C Cins : ℝ) : Prop :=
  insertionRegimeV2 p (4*C) → InsertionConstantsAtStatementV2 C →
    orbitalValid p.geometry w → w.bound ≤ 2/size p.geometry → w.cost ≤ 1 →
    1 ≤ j → j ≤ 2*p.N → 5*C ≤ Cins →
    LowModeLatticeStatementV2 p.geometry f.frequencies → PlaneWaveInsertionStatement p j f w →
    FrameEnergyStatement p j f Cins

def FourierFrameAtStatementV2 (p : Parameters) (Cins Cf : ℝ) : Prop :=
  0 < Cf ∧ ∃ w : Orbital, orbitalValid p.geometry w ∧
    w.bound ≤ 2/size p.geometry ∧ w.cost ≤ 1 ∧
    ∀ j, 1 ≤ j → j ≤ 2*p.N → ∃ f : FrameData p.geometry j, ∃ Cframe : ℝ,
      0 < Cframe ∧ size p.geometry*Cframe/Cf ≤ (f.frequencies.card : ℝ) ∧
      LowModeLatticeStatementV2 p.geometry f.frequencies ∧
      PlaneWaveInsertionStatement p j f w ∧
      FrameBoundStatement p j f Cframe ∧ FrameEnergyStatement p j f Cins

def FourierFrameStatementV2 : Prop :=
  ∃ Ccut Cins Cf : ℝ, 0 < Ccut ∧ 0 < Cins ∧ 0 < Cf ∧
    InsertionConstantsAtStatementV2 (Ccut/4) ∧ 5*(Ccut/4) ≤ Cins ∧
    ∀ p : Parameters, insertionRegimeV2 p Ccut → FourierFrameAtStatementV2 p Cins Cf

def InsertionFrameTraceStatementV2 (p : Parameters) : Prop :=
  parametersValid p → ∀ j W (f : FrameData p.geometry j) Cins Cframe,
    1 ≤ j → boundedField W → 0 < Cframe →
    FrameBoundStatement p j f Cframe → FrameEnergyStatement p j f Cins →
    InsertionFrameTraceStatement p j W f Cins Cframe

def PositivePermutationStatementV2 (p : Parameters) : Prop :=
  parametersValid p → ∀ j W (f : FrameData p.geometry j), 1 ≤ j → boundedField W →
    PositivePermutationStatement p j W f

def FrameRatioStatementV2 (p : Parameters) (Cins Cf : ℝ) : Prop :=
  parametersValid p → FourierFrameAtStatementV2 p Cins Cf →
    InsertionFrameTraceStatementV2 p → PositivePermutationStatementV2 p →
    FrameRatioStatement p Cins Cf

def InsertionPartitionStatementV2 (p : Parameters) (Cins Cf : ℝ) : Prop :=
  parametersValid p → 0 < Cf → NonzeroSectorsStatement p → HeatSummabilityStatement p →
    FrameRatioStatement p Cins Cf → InsertionPartitionStatement p Cins Cf

theorem cutoffMass_from_normalized_v2 (h : NormalizedInsertionStatementV2) :
    CutoffMassStatementV2 := by
  obtain ⟨C, hC, hm, _, _⟩ := h
  exact ⟨C, hC, hm⟩

theorem normalizationGradient_from_normalized_v2 (h : NormalizedInsertionStatementV2) :
    NormalizationGradientStatementV2 := by
  obtain ⟨C, hC, hm, hg, _⟩ := h
  exact ⟨C, hC, hm, hg⟩

theorem fourierFrame_forget_v2 (p : Parameters) (Cins Cf : ℝ)
    (h : FourierFrameAtStatementV2 p Cins Cf) : FourierFrameStatement p Cins Cf := by
  obtain ⟨_, w, _, _, _, hf⟩ := h
  intro j hj hmax
  obtain ⟨f, Cframe, hc, hn, _, _, hb, he⟩ := hf j hj hmax
  exact ⟨f, Cframe, hc, hn, hb, he⟩

theorem positivePermutation_vacuum_false_v2 (p : Parameters) (W : Point → ℝ)
    (f : FrameData p.geometry 0) : ¬ PositivePermutationStatement p 0 W f := by
  simp [PositivePermutationStatement, distinguishedPartition]

theorem rawIncrement_from_partition_v2 (p : Parameters) (Cins Cf : ℝ)
    (hp : parametersValid p) (hf : 0 < Cf) (hn : NonzeroSectorsStatement p)
    (hs : HeatSummabilityStatement p) (hr : FrameRatioStatement p Cins Cf)
    (h : InsertionPartitionStatementV2 p Cins Cf) : RawIncrementStatement p Cins Cf :=
  rawIncrement_from_partition p Cins Cf hp.2.2.2.1 (h hp hf hn hs hr)

end SFLean.Full.Fix2.THM1
