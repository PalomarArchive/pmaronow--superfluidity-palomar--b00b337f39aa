module

public import SFLean.Full.Thermal.Energy.EntropyInterface

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Energy

def lowerConstant : Geometry → ℝ
  | .torus _ => cubeConstant/4
  | .container _ => cubeConstant/16

def globalCoefficient (p : Parameters) : ℝ :=
  match p.geometry with
  | .torus _ => cubeConstant * p.alpha * (1 - (density p)⁻¹)
  | .container _ => 3*cubeConstant/16*p.alpha -
      cubeConstant/2*Real.rpow p.alpha (5/2 : ℝ)/density p

def GeometryMeasureStatement (g : Geometry) : Prop :=
  pointLaw g (physicalRegion g) ≠ ⊤ ∧ regionSize g univ = size g

def GlobalKineticStatement (p : Parameters) : Prop :=
  ∀ σ : State p.geometry p.N, stateValid (radius p) univ σ → finiteKinetic σ →
    globalCoefficient p * (p.N : ℝ) ≤ stateKinetic σ

def rawLower (p : Parameters) (C : ℝ) : ℝ :=
  globalCoefficient p / 2 * (p.N : ℝ) - p.T*(p.N : ℝ) -
    C*p.T*size p.geometry*(zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ))

def RawLowerStatement (p : Parameters) (C : ℝ) : Prop :=
  ∀ σ : State p.geometry p.N, stateValid (radius p) univ σ → finiteKinetic σ →
    finiteEntropy σ ∧ rawLower p C ≤ functional p (fun _ => 0) σ

def PerParticleStatement (p : Parameters) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ 2*p.N →
    freeEnergy p i (fun _ => 0) / (i : ℝ) ≤ freeEnergy p j (fun _ => 0) / (j : ℝ)

def LowerAdditionStatement (p : Parameters) (c : ℝ) : Prop :=
  ∀ k, k ≤ p.N → freeEnergy p p.N (fun _ => 0) + c*p.alpha*(k : ℝ) ≤
    freeEnergy p (p.N+k) (fun _ => 0)

def UpperIncrementStatement (p : Parameters) (C : ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 2*p.N → ∀ W, boundedField W →
    freeEnergy p j W - freeEnergy p (j-1) W ≤ C*p.alpha

def IncrementTemperatureCondition (p : Parameters) (Cf : ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 2*p.N →
    p.T * max (Real.log (Cf*(j : ℝ)/size p.geometry)) 0 ≤ p.alpha/4

def EnergyTargetStatement (p : Parameters) (c C : ℝ) : Prop :=
  (∀ j, j ≤ 2*p.N → nonzeroSector p.geometry (radius p) j ∧
    ∀ W, boundedField W → partitionValid p j W) ∧
  c*p.alpha*(p.N : ℝ) ≤ freeEnergy p p.N (fun _ => 0) ∧
  PerParticleStatement p ∧ LowerAdditionStatement p c ∧ UpperIncrementStatement p C

theorem zeroField_bounded : boundedField (fun _ => 0) := by
  exact ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩

theorem functional_zero (p : Parameters) {j : ℕ} (σ : State p.geometry j) :
    functional p (fun _ => 0) σ = stateKinetic σ - p.T * entropy σ := by
  simp [functional, expect, particleSum]

theorem globalKinetic_from_geometries (p : Parameters)
    (ht : TorusGlobalKineticStatement p) (hc : ContainerGlobalKineticStatement p) :
    GlobalKineticStatement p := by
  rcases p with ⟨g, N, alpha, T⟩
  cases g with
  | torus L =>
    intro σ hσ hk
    simpa only [globalCoefficient] using ht L rfl σ hσ hk
  | container U =>
    intro σ hσ hk
    simpa only [globalCoefficient] using hc U rfl σ hσ hk

theorem rawLower_from_kinetic_entropy (p : Parameters) (C : ℝ)
    (hp : parametersValid p) (hm : GeometryMeasureStatement p.geometry)
    (hk : GlobalKineticStatement p) (he : KineticEntropyStatement (1/2) C) :
    RawLowerStatement p C := by
  intro σ hσ hf
  have hh := he (by norm_num) p.geometry hp.1 (radius p) p.N univ σ isOpen_univ
    (by simpa using hm.1) hσ hf p.T hp.2.2.2.1
  refine ⟨hh.1, ?_⟩
  rw [hm.2] at hh
  rw [functional_zero]
  have hkin := hk σ hσ hf
  simp only [rawLower]
  nlinarith [hh.2]

theorem freeEnergy_lower_from_raw (p : Parameters) (d : ThermalData p.geometry)
    (C : ℝ) (hn : NonzeroSectorsStatement p) (hg : GibbsStateStatement p d)
    (heq : GibbsEqualityStatement p d) (hr : RawLowerStatement p C) :
    rawLower p C ≤ freeEnergy p p.N (fun _ => 0) := by
  have hs := hg p.N (hn p.N (by omega)) (fun _ => 0) zeroField_bounded
  have hh := hr (gibbs p d p.N (fun _ => 0)) hs.2.1 hs.2.2.1
  rw [heq p.N (fun _ => 0) zeroField_bounded hs] at hh
  exact hh.2

theorem perParticle_from_entropy (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p) (hn : NonzeroSectorsStatement p)
    (hg : GibbsStateStatement p d) (heq : GibbsEqualityStatement p d)
    (hv : GibbsVariationStatement p) (hm : EntropyPerParticleStatement p) :
    PerParticleStatement p := by
  intro i j hi hij hj
  have hs := hg j (hn j hj) (fun _ => 0) zeroField_bounded
  obtain ⟨ρ, hρ, hρk, hρe, _, hkin, hent⟩ :=
    hm j i hij (by omega) (gibbs p d j (fun _ => 0)) hs.2.1 hs.2.2.1 hs.2.2.2
  have hsi := hg i (hn i (by omega)) (fun _ => 0) zeroField_bounded
  have hvar := hv i (fun _ => 0) zeroField_bounded hsi.1 ρ hρ hρk hρe
    (by
      have hz : particleSum (j:=i) (fun _ => 0) = (fun _ => (0 : ℝ)) := by
        funext X
        simp [particleSum]
      rw [hz]
      exact integrable_zero _ _ _)
  rw [functional_zero] at hvar
  have hgj := heq j (fun _ => 0) zeroField_bounded hs
  rw [functional_zero] at hgj
  have hiR : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  apply (div_le_div_iff₀ hiR hjR).2
  have hvar' := mul_le_mul_of_nonneg_left hvar hjR.le
  have he' := mul_le_mul_of_nonneg_left hent hp.2.2.2.1.le
  nlinarith

theorem addition_from_perParticle (p : Parameters) (c : ℝ) (hp : 0 < p.N)
    (hm : PerParticleStatement p)
    (hl : c*p.alpha*(p.N : ℝ) ≤ freeEnergy p p.N (fun _ => 0)) :
    LowerAdditionStatement p c := by
  intro k hk
  have h := hm p.N (p.N+k) (by omega) (by omega) (by omega)
  have hN : (0 : ℝ) < p.N := by exact_mod_cast hp
  have hNk : (0 : ℝ) < ((p.N+k : ℕ) : ℝ) := by exact_mod_cast (show 0 < p.N+k by omega)
  have hh := (div_le_div_iff₀ hN hNk).1 h
  have hlow := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ k by positivity)
  push_cast at hh
  nlinarith

theorem upper_from_raw (p : Parameters) (Cins Cf : ℝ) (ha : 1 ≤ p.alpha)
    (hr : RawIncrementStatement p Cins Cf) (ht : IncrementTemperatureCondition p Cf) :
    UpperIncrementStatement p (Cins+5/4) := by
  intro j hj hmax W hW
  have h := hr j hj hmax W hW
  have hb := ht j hj hmax
  nlinarith

theorem energy_assembly (p : Parameters) (d : ThermalData p.geometry)
    (c C Cins Cf : ℝ) (hp : parametersValid p) (ha : 1 ≤ p.alpha)
    (hn : NonzeroSectorsStatement p) (hg : GibbsStateStatement p d)
    (heq : GibbsEqualityStatement p d) (hv : GibbsVariationStatement p)
    (he : EntropyPerParticleStatement p) (hl : RawLowerStatement p C)
    (habsorb : c*p.alpha*(p.N : ℝ) ≤ rawLower p C)
    (hi : RawIncrementStatement p Cins Cf) (ht : IncrementTemperatureCondition p Cf) :
    EnergyTargetStatement p c (Cins+5/4) := by
  have hlow := habsorb.trans (freeEnergy_lower_from_raw p d C hn hg heq hl)
  have hmono := perParticle_from_entropy p d hp hn hg heq hv he
  refine ⟨?_, hlow, hmono, addition_from_perParticle p c hp.2.1 hmono hlow,
    upper_from_raw p Cins Cf ha hi ht⟩
  intro j hj
  exact ⟨hn j hj, fun W hW => (hg j (hn j hj) W hW).1⟩

end SFLean.Full.Thermal.Energy
