module

public import SFLean.Full.Routes.Splits

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace SFLean.Full.Routes

def planeLaw : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)

def noiseContext {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → Noise) (G : MeasurableSpace Ω) : Prop :=
  IsProbabilityMeasure μ ∧ @Measurable Ω Noise m inferInstance N ∧
    @Measure.map Ω Noise m inferInstance N μ = noiseLaw ∧ G ≤ m ∧
    ∀ A : Set Ω, MeasurableSet[G] A → ∀ E : Set Noise, MeasurableSet E →
      μ (A ∩ N ⁻¹' E) = μ A * noiseLaw E

def dyadicPast {Ω : Type} (G : MeasurableSpace Ω) (N : Ω → Noise) (u : ℕ) : MeasurableSpace Ω :=
  G ⊔ MeasurableSpace.comap N (revealed u)

def densityDomination {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (F : MeasurableSpace Ω)
    (Z : Ω → Fin 2 → ℝ) (c : ℝ) : Prop :=
  ∀ A : Set Ω, MeasurableSet[F] A → ∀ E : Set (Fin 2 → ℝ), MeasurableSet E →
    μ (A ∩ Z ⁻¹' E) ≤ ENNReal.ofReal c * μ A * planeLaw E

def densityGiven {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (F : MeasurableSpace Ω)
    (Z : Ω → Fin 2 → ℝ) (c : ℝ) : Prop :=
  ∃ f : Ω × (Fin 2 → ℝ) → ℝ≥0∞,
    @Measurable _ _ (@MeasurableSpace.prod _ _ F inferInstance) inferInstance f ∧
    (∀ ω z, f (ω,z) ≤ ENNReal.ofReal c) ∧
    (∀ᵐ ω ∂μ, (∫⁻ z, f (ω,z) ∂planeLaw) = 1) ∧
    ∀ E : Set (Fin 2 → ℝ), MeasurableSet E → ∀ᵐ ω ∂μ,
      ENNReal.ofReal (condExp F μ (fun a => if Z a ∈ E then (1:ℝ) else 0) ω) =
        ∫⁻ z in E, f (ω,z) ∂planeLaw

def ConditionalDensityFromDominationStatement : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) (F : MeasurableSpace Ω)
    (Z : Ω → Fin 2 → ℝ) (c : ℝ), IsProbabilityMeasure μ → F ≤ m →
    @Measurable Ω (Fin 2 → ℝ) m inferInstance Z → 0 ≤ c →
      @densityDomination Ω m μ F Z c → @densityGiven Ω m μ F Z c

def GeneralDyadicDominationStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → Noise) G,
    noiseContext μ N G → ∀ u k : ℕ, 1 ≤ k →
    densityDomination μ (dyadicPast G N u) (fun ω => transverse (u+k) (N ω))
      (cdensity^2*(k:ℝ)^(-(3:ℝ)/2))

def GeneralDyadicDensityStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → Noise) G,
    noiseContext μ N G → ∀ u k : ℕ, 1 ≤ k →
    densityGiven μ (dyadicPast G N u) (fun ω => transverse (u+k) (N ω))
      (cdensity^2*(k:ℝ)^(-(3:ℝ)/2))

def GeneralDyadicFloorStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → Noise) G,
    noiseContext μ N G → ∀ u k : ℕ, 1 ≤ k → ∀ w : Fin 2 → ℤ,
    ∀ᵐ ω ∂μ, condExp (dyadicPast G N u) μ
      (fun a => if (fun j => ⌊position (N a) j (u+k)/8⌋) = w then (1:ℝ) else 0) ω ≤
        64*cdensity^2*(k:ℝ)^(-(3:ℝ)/2)

def GeneralDyadicPeriodicStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → Noise) G,
    noiseContext μ N G → ∀ u k K : ℕ, 1 ≤ k → k ≤ K → ∀ w : Fin 2 → ZMod K,
    ∀ᵐ ω ∂μ, condExp (dyadicPast G N u) μ
      (fun a => if (fun j => (⌊position (N a) j (u+k)⌋ : ZMod K)) = w then (1:ℝ) else 0) ω ≤
        4*cdensity^2*(k:ℝ)^(-(3:ℝ)/2)

def DyadicGeneralStatement : Prop :=
  GeneralDyadicDensityStatement ∧ GeneralDyadicFloorStatement ∧ GeneralDyadicPeriodicStatement

end SFLean.Full.Routes
