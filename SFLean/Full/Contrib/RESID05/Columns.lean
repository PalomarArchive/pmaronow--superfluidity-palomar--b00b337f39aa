module

public import SFLean.W.RESID05.Series

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.Contrib.RESID05

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def normalizedColumn (p : Parameters) (d : ThermalData p.geometry)
    (F : Config p.N → ℝ) (_hpos : 0 < tiltMoment p d F)
    (Z : Config p.N) : Jet p.geometry p.N :=
  ((Real.exp (F Z) : ℂ) / (Real.sqrt (tiltMoment p d F) : ℂ)) •
    SFLean.Full.W.RESID05.rootColumn (gibbs p d p.N (fun _ => 0)) Z

def normalizedKernel (p : Parameters) (d : ThermalData p.geometry)
    (F : Config p.N → ℝ) (_hpos : 0 < tiltMoment p d F)
    (ZX : Config p.N × Config p.N) : ℂ :=
  (Real.exp (F ZX.1) : ℂ) * halfKernel (gibbs p d p.N (fun _ => 0)) ZX.2 ZX.1 /
    (Real.sqrt (tiltMoment p d F) : ℂ)

/-- A sufficient spectral smoothing estimate in the actual jet norm. -/
def GibbsRootJetSummabilityStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    Summable (fun k => Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) *
      ‖(gibbs p d p.N (fun _ => 0)).vector k‖)

/-- Joint measurability for the fixed scalar representatives of these columns. -/
def NormalizedColumnMeasurabilityStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    Summable (fun k => Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) *
      ‖(gibbs p d p.N (fun _ => 0)).vector k‖) →
    ∀ F : Config p.N → ℝ, Measurable F → symmetricReal p.N F →
    (range F).Finite → (∃ M : ℝ, ∀ X, |F X| ≤ M) →
    Integrable (fun X => Real.exp (2 * F X)) (equilibriumLaw p d) →
    ∀ hpos : 0 < tiltMoment p d F,
    AEStronglyMeasurable
      (fun ZX : Config p.N × Config p.N => (normalizedColumn p d F hpos ZX.1).1 ZX.2)
      ((configLaw p.geometry p.N).prod (configLaw p.geometry p.N))

/-- A version carrying the displayed measurable kernel as the scalar representative. -/
def HalfKernelColumnsStatementV3 : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), parametersValid p →
    SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d →
    SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d →
    ∀ F : Config p.N → ℝ, Measurable F → symmetricReal p.N F →
    (range F).Finite → (∃ M : ℝ, ∀ X, |F X| ≤ M) →
    Integrable (fun X => Real.exp (2 * F X)) (equilibriumLaw p d) →
    ∀ hpos : 0 < tiltMoment p d F,
    ∃ v : Config p.N → Jet p.geometry p.N,
      MemLp v 2 (configLaw p.geometry p.N) ∧
      StronglyMeasurable (normalizedKernel p d F hpos) ∧
      (∀ᵐ Z ∂configLaw p.geometry p.N,
        v Z ∈ formDomain p.geometry (radius p) p.N univ true) ∧
      (∫ Z, ‖(v Z).1‖ ^ 2 ∂configLaw p.geometry p.N) = 1 ∧
      ∀ᵐ Z ∂configLaw p.geometry p.N,
        (v Z).1 =ᵐ[configLaw p.geometry p.N] fun X => normalizedKernel p d F hpos (Z, X)

end SFLean.Full.Contrib.RESID05
