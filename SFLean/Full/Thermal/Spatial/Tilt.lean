module

public import SFLean.Full.Thermal.Spatial.Localization

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Spatial
open Energy

def halfKernel {g : Geometry} {j : ℕ} (σ : State g j) (X Y : Config j) : ℂ :=
  ∑' k, (Real.sqrt (σ.weight k) : ℂ) * (σ.vector k).1 X * star ((σ.vector k).1 Y)

def companionRelation (p : Parameters) (d : ThermalData p.geometry)
    (G : Config p.N → ℝ) (τ : State p.geometry p.N) : Prop :=
  ∀ᵐ X ∂configLaw p.geometry p.N, ∀ᵐ Y ∂configLaw p.geometry p.N,
    Integrable (fun Z => halfKernel (gibbs p d p.N (fun _ => 0)) X Z *
      (Real.exp (2*G Z) : ℂ) * halfKernel (gibbs p d p.N (fun _ => 0)) Z Y)
      (configLaw p.geometry p.N) ∧
    stateKernel τ X Y = (∫ Z, halfKernel (gibbs p d p.N (fun _ => 0)) X Z *
      (Real.exp (2*G Z) : ℂ) * halfKernel (gibbs p d p.N (fun _ => 0)) Z Y
      ∂configLaw p.geometry p.N) / (tiltMoment p d G : ℂ)

def TiltSpectralStatement (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∀ G, multiplierValid p.geometry p.N G →
    Integrable (fun X => Real.exp (2*G X)) (equilibriumLaw p d) ∧ 0 < tiltMoment p d G ∧
    ∃ σ τ : State p.geometry p.N,
      stateValid (radius p) univ σ ∧ finiteKinetic σ ∧ finiteEntropy σ ∧
      stateValid (radius p) univ τ ∧ finiteKinetic τ ∧ finiteEntropy τ ∧
      tiltRelation p d G σ ∧ companionRelation p d G τ ∧ entropy σ = entropy τ ∧
      Integrable G (positionLaw σ) ∧ Integrable (gradientSq G) (positionLaw σ)

def TiltEnergyStatement (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∀ G, multiplierValid p.geometry p.N G → ∀ σ τ : State p.geometry p.N,
    stateValid (radius p) univ σ → finiteKinetic σ →
    stateValid (radius p) univ τ → finiteKinetic τ →
    tiltRelation p d G σ → companionRelation p d G τ →
      stateKinetic σ = stateKinetic τ + expect σ (gradientSq G)

def TiltRelativeEntropyStatement (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∀ G, multiplierValid p.geometry p.N G → ∀ σ τ : State p.geometry p.N,
    stateValid (radius p) univ σ → finiteKinetic σ → finiteEntropy σ →
    stateValid (radius p) univ τ → finiteKinetic τ → finiteEntropy τ →
    tiltRelation p d G σ → companionRelation p d G τ → 0 < tiltMoment p d G →
      functional p (fun _ => 0) τ - freeEnergy p p.N (fun _ => 0) ≤
        p.T*(2*expect σ G - Real.log (tiltMoment p d G))

def DiagonalTiltStatement (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∀ G, multiplierValid p.geometry p.N G →
    Integrable (fun X => Real.exp (2*G X)) (equilibriumLaw p d) ∧ 0 < tiltMoment p d G ∧
    ∃ σ : State p.geometry p.N,
      stateValid (radius p) univ σ ∧ finiteKinetic σ ∧ finiteEntropy σ ∧
      tiltRelation p d G σ ∧ Integrable G (positionLaw σ) ∧
      Integrable (gradientSq G) (positionLaw σ) ∧
      functional p (fun _ => 0) σ - freeEnergy p p.N (fun _ => 0) ≤
        expect σ (gradientSq G) + p.T*(2*expect σ G - Real.log (tiltMoment p d G))

theorem diagonalTilt_assembly (p : Parameters) (d : ThermalData p.geometry)
    (hs : TiltSpectralStatement p d) (he : TiltEnergyStatement p d)
    (hr : TiltRelativeEntropyStatement p d) : DiagonalTiltStatement p d := by
  intro G hG
  obtain ⟨hi, hpos, σ, τ, hσ, hkσ, hSσ, hτ, hkτ, hSτ, ht, hc, hspec, hGσ, hgrad⟩ := hs G hG
  refine ⟨hi, hpos, σ, hσ, hkσ, hSσ, ht, hGσ, hgrad, ?_⟩
  have he' := he G hG σ τ hσ hkσ hτ hkτ ht hc
  have hr' := hr G hG σ τ hσ hkσ hSσ hτ hkτ hSτ ht hc hpos
  rw [functional_zero] at hr' ⊢
  rw [he', hspec]
  linarith

end SFLean.Full.Thermal.Spatial
