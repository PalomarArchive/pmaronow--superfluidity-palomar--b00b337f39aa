module

public import SFLean.Full.Thermal.Sandwich.Evolution
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! The finite Gram matrix replaces alternating powers of the continuum Hilbert space. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators Topology ComplexOrder
namespace SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def FormDomainPairSummabilityStatement (K : Hamiltonian H I) : Prop :=
  HeatRegular K → ∀ f ∈ formDomain K, ∀ g ∈ formDomain K,
    Summable (fun i => (K.energy i : ℂ) * star (inner ℂ (K.basis i) f) *
      inner ℂ (K.basis i) g)

def GramPositivityStatement (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : Prop :=
  ∀ (k : ℕ) (v : Fin k → H), LinearIndependent ℂ v → (gram v).PosDef

def GramDifferentiationStatement (S : SandwichData H I) : Prop :=
  FormDomainPairSummabilityStatement S.tilted → ValidSandwich S →
    EvolutionEnergyStatement S →
    (∀ s ∈ Ioc 0 S.time, ∀ f, evolution S s f ∈ formDomain S.tilted) →
    ∀ (k : ℕ) (v : Fin k → H) (s : ℝ), s ∈ Ioc 0 S.time →
      ∃ D : Matrix (Fin k) (Fin k) ℂ,
        (∀ i j, HasDerivAt (fun t => gram (fun r => evolution S t (v r)) i j) (D i j) s) ∧
        (-D - (2 : ℂ) • formMatrix S.tilted (fun i => evolution S s (v i))).PosSemidef

def GramLogDifferentiationStatement : Prop :=
  ∀ (k : ℕ) (G : ℝ → Matrix (Fin k) (Fin k) ℂ)
    (D : Matrix (Fin k) (Fin k) ℂ) (s : ℝ),
    (G s).PosDef → (∀ i j, HasDerivAt (fun t => G t i j) (D i j) s) →
      HasDerivAt (fun t => Real.log (G t).det.re) (((G s)⁻¹ * D).trace.re) s

def InverseGramTraceStatement : Prop :=
  ∀ (k : ℕ) (G D Q : Matrix (Fin k) (Fin k) ℂ),
    G.PosDef → (-D - (2 : ℂ) • Q).PosSemidef →
      (G⁻¹ * D).trace.re ≤ -2 * (G⁻¹ * Q).trace.re

def FrameOrthonormalizationStatement (K : Hamiltonian H I) : Prop :=
  FormDomainPairSummabilityStatement K → HeatRegular K →
    ∀ (k : ℕ) (v : Fin k → H), LinearIndependent ℂ v →
      (∀ i, v i ∈ formDomain K) →
      ∃ w : Fin k → H, Orthonormal ℂ w ∧ (∀ i, w i ∈ formDomain K) ∧
        (∑ i, formValue K (w i)) = ((gram v)⁻¹ * formMatrix K v).trace.re

def occupation {k : ℕ} (K : Hamiltonian H I) (v : Fin k → H) (i : I) : ℝ :=
  ∑ j, ‖inner ℂ (K.basis i) (v j)‖ ^ 2

def BesselOccupationStatement (K : Hamiltonian H I) : Prop :=
  FormDomainPairSummabilityStatement K → HeatRegular K →
    ∀ (k : ℕ) (v : Fin k → H), Orthonormal ℂ v →
      (∀ j, v j ∈ formDomain K) →
      (∀ i, occupation K v i ∈ Icc 0 1) ∧
      HasSum (occupation K v) (k : ℝ) ∧
      Summable (fun i => K.energy i * occupation K v i) ∧
      (∑ j, formValue K (v j)) = ∑' i, K.energy i * occupation K v i

def ScalarFillingStatement (K : Hamiltonian H I) : Prop :=
  HeatRegular K → ∀ (k : ℕ) (w : I → ℝ),
    (∀ i, w i ∈ Icc 0 1) → HasSum w (k : ℝ) →
      Summable (fun i => K.energy i * w i) →
      lowestEnergySum K k ≤ ∑' i, K.energy i * w i

def FrameMinmaxStatement (K : Hamiltonian H I) : Prop :=
  HeatRegular K → ∀ (k : ℕ) (v : Fin k → H), Orthonormal ℂ v →
    (∀ i, v i ∈ formDomain K) → lowestEnergySum K k ≤ ∑ i, formValue K (v i)

def GramLogRateStatement (S : SandwichData H I) : Prop :=
  ∀ (k : ℕ) (v : Fin k → H), LinearIndependent ℂ v →
    ∀ s ∈ Ioc 0 S.time, ∃ d : ℝ,
      HasDerivAt (gramLog S v) d s ∧ d ≤ -2 * lowestEnergySum S.tilted k

def GramLogContinuityStatement (S : SandwichData H I) : Prop :=
  GramPositivityStatement H → ValidSandwich S →
    (∀ f : H, ContinuousOn (fun s => evolution S s f) (Icc 0 S.time)) →
    (∀ s ∈ Icc 0 S.time, Function.Injective (evolution S s)) →
    ∀ (k : ℕ) (v : Fin k → H), LinearIndependent ℂ v →
      ContinuousOn (gramLog S v) (Icc 0 S.time)

def LogDetIntegrationStatement : Prop :=
  ∀ (g : ℝ → ℝ) (δ C : ℝ), 0 < δ → ContinuousOn g (Icc 0 δ) →
    (∀ s ∈ Ioo 0 δ, ∃ d : ℝ, HasDerivAt g d s ∧ d ≤ C) →
      g δ ≤ g 0 + δ * C

def GramEndpointStatement (S : SandwichData H I) : Prop :=
  evolution S 0 = 1 → evolution S S.time = sandwich S →
    ∀ (k : ℕ) (v : Fin k → H) (x : Fin k → ℝ), Orthonormal ℂ v →
      (∀ i, 0 < x i) → (∀ i, sandwich S (v i) = (x i : ℂ) • v i) →
        gramLog S v 0 = 0 ∧ gramLog S v S.time = 2 * ∑ i, Real.log (x i)

def FiniteEigenframeVolumeStatement (S : SandwichData H I) : Prop :=
  ∀ (k : ℕ) (v : Fin k → H) (x : Fin k → ℝ), Orthonormal ℂ v →
    (∀ i, 0 < x i) → (∀ i, sandwich S (v i) = (x i : ℂ) • v i) →
      (∑ i, Real.log (x i)) ≤ -S.time * lowestEnergySum S.tilted k

theorem frameMinmax (K : Hamiltonian H I)
    (hsum : FormDomainPairSummabilityStatement K)
    (hbessel : BesselOccupationStatement K) (hfilling : ScalarFillingStatement K) :
    FrameMinmaxStatement K := by
  intro hK k v hv hD
  obtain ⟨hw, hm, he, hq⟩ := hbessel hsum hK k v hv hD
  rw [hq]
  exact hfilling hK k (occupation K v) hw hm he

theorem gramLogRate (S : SandwichData H I) (hS : ValidSandwich S)
    (hsum : FormDomainPairSummabilityStatement S.tilted)
    (henergy : EvolutionEnergyStatement S)
    (hdom : ∀ s ∈ Ioc 0 S.time, ∀ f, evolution S s f ∈ formDomain S.tilted)
    (hinj : ∀ s ∈ Icc 0 S.time, Function.Injective (evolution S s))
    (hpos : GramPositivityStatement H) (hdiff : GramDifferentiationStatement S)
    (hlog : GramLogDifferentiationStatement) (htrace : InverseGramTraceStatement)
    (hortho : FrameOrthonormalizationStatement S.tilted)
    (hminmax : FrameMinmaxStatement S.tilted) : GramLogRateStatement S := by
  intro k v hv s hs
  let w : Fin k → H := fun i => evolution S s (v i)
  have hw : LinearIndependent ℂ w := hv.map' (evolution S s).toLinearMap
    (LinearMap.ker_eq_bot.mpr (hinj s ⟨hs.1.le, hs.2⟩))
  have hG := hpos k w hw
  obtain ⟨D, hD, hQ⟩ := hdiff hsum hS henergy hdom k v s hs
  obtain ⟨z, hz, hzD, hzeq⟩ := hortho hsum hS.2.2.1 k w hw (fun i => hdom s hs (v i))
  refine ⟨((gram w)⁻¹ * D).trace.re, hlog k
    (fun t => gram (fun i => evolution S t (v i))) D s hG hD, ?_⟩
  have h₁ := htrace k (gram w) D (formMatrix S.tilted w) hG hQ
  have h₂ := hminmax hS.2.2.1 k z hz hzD
  rw [hzeq] at h₂
  linarith

theorem finiteEigenframeVolume (S : SandwichData H I) (hS : ValidSandwich S)
    (hrate : GramLogRateStatement S)
    (hcontinuity : ∀ (k : ℕ) (v : Fin k → H), LinearIndependent ℂ v →
      ContinuousOn (gramLog S v) (Icc 0 S.time))
    (hzero : evolution S 0 = 1) (hend : evolution S S.time = sandwich S)
    (hintegrate : LogDetIntegrationStatement) (hendpoint : GramEndpointStatement S) :
    FiniteEigenframeVolumeStatement S := by
  intro k v x hv hx heig
  have hli := hv.linearIndependent
  have hb := hintegrate (gramLog S v) S.time (-2 * lowestEnergySum S.tilted k)
    hS.1 (hcontinuity k v hli) (fun s hs => hrate k v hli s ⟨hs.1, hs.2.le⟩)
  obtain ⟨hz, hd⟩ := hendpoint hzero hend k v x hv hx heig
  rw [hz, hd] at hb
  nlinarith

end SFLean.Full.Thermal.Sandwich
