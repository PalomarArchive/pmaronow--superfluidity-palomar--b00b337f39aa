module

public import SFLean.Full.Contrib.CRM.Model
public import SFLean.Full.Contrib.AFD.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.CRM
open SFLean.Full.Thermal.Energy

/-- Common selection problem on the actual supported form carrier. -/
def WeakBasisStatement : Prop :=
  ∀ p : Parameters, parametersValid p → SFLean.Full.Fix2.THM1.WeakEigenbasisStatementV2 p

/-- Literal reuse of the general comparison already assigned in AFD. -/
def HeatComparisonStatement : Prop := AFD.HeatComparisonStatement

def DistinguishedBasis (p : Parameters) (n : ℕ) (E : ℕ → ℝ)
    (v : ℕ → Jet p.geometry (n+1)) : Prop :=
  Monotone E ∧ Tendsto E atTop atTop ∧
  Orthonormal ℂ (fun k => (v k).1) ∧
  closure (Submodule.span ℂ (range (fun k => (v k).1)) :
    Set (Scalar p.geometry (n+1))) =
      closure (Prod.fst '' distinguishedDomain p.geometry (radius p) n) ∧
  (∀ k, v k ∈ distinguishedDomain p.geometry (radius p) n ∧
    ∀ u ∈ distinguishedDomain p.geometry (radius p) n,
      formPair (fun _ => 0) u (v k) = (E k : ℂ) * inner ℂ u.1 (v k).1)

def DistinguishedBasisStatement : Prop :=
  ∀ p : Parameters, parametersValid p → ∀ n,
    nonzeroSector p.geometry (radius p) (n+1) → ∃ E v, DistinguishedBasis p n E v

def DistinguishedMinmaxStatement : Prop :=
  ∀ p : Parameters, parametersValid p → ∀ n E v, DistinguishedBasis p n E v → ∀ k,
    minmaxOn (distinguishedDomain p.geometry (radius p) n) (fieldEnergy (fun _ => 0)) k =
      (E k : EReal)

def DistinguishedExpansionStatement : Prop :=
  ∀ p : Parameters, parametersValid p → ∀ n E v, DistinguishedBasis p n E v →
    ∀ u ∈ distinguishedDomain p.geometry (radius p) n, ‖u.1‖ = 1 →
      HasSum (fun k => ‖inner ℂ (v k).1 u.1‖^2) 1 ∧
      Summable (fun k => E k * ‖inner ℂ (v k).1 u.1‖^2) ∧
      (∑' k, E k * ‖inner ℂ (v k).1 u.1‖^2) = fieldEnergy (fun _ => 0) u

/-- Jensen and frame summation contain no periodic or wall input. -/
def FrameTraceStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    (∃ d : ThermalData p.geometry, MinmaxBasisStatement p d) → HeatSummabilityStatement p →
    ∀ n E v, DistinguishedBasis p n E v →
    (∀ k, minmaxOn (distinguishedDomain p.geometry (radius p) n)
      (fieldEnergy (fun _ => 0)) k = (E k : EReal)) →
    (∀ u ∈ distinguishedDomain p.geometry (radius p) n, ‖u.1‖ = 1 →
      HasSum (fun k => ‖inner ℂ (v k).1 u.1‖^2) 1 ∧
      Summable (fun k => E k * ‖inner ℂ (v k).1 u.1‖^2) ∧
      (∑' k, E k * ‖inner ℂ (v k).1 u.1‖^2) = fieldEnergy (fun _ => 0) u) →
    ∀ (f : FrameData p.geometry (n+1)) Cins Cframe,
      0 < Cframe → FrameBoundStatement p (n+1) f Cframe →
      SFLean.Full.Thermal.Energy.FrameEnergyStatement p (n+1) f Cins →
      InsertionFrameTraceStatement p (n+1) (fun _ => 0) f Cins Cframe

end SFLean.Full.Contrib.CRM
