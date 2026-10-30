module

public import SFLean.Full.Torus.LimitAssembly
public import SFLean.Full.Operators.Heat

@[expose] public section

/-! Second-level split of Lemmas 10.2–10.3; all forms are the frozen concrete forms. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

def LocalEndpointDisplacementStatement : Prop :=
  LocalChartStatement → ∀ p, standing p → ∀ E, ValidTables p E →
    ∀ i ∈ rows p E, ∀ j ∈ slots p E, ∀ ω ∈ permitted p E i j,
      displacement (side p) ω =
        nearestLift p (cellCenter p (anchor p E i)) (E.1.2 j) -
        nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i)
def WindingCycleReductionStatement : Prop :=
  LocalEndpointDisplacementStatement → LocalChartStatement → TableValidityStatement →
    CyclicWindingStatement

def scaledSide (L s : Length) : Length := ⟨L.val/s.val,div_pos L.property s.property⟩
def scaleConfig (N : ℕ) (L s : Length)
    (X : SFLean.Full.Operators.Configuration N L) :
    SFLean.Full.Operators.Configuration N (scaledSide L s) :=
  SFLean.Full.Operators.project N (scaledSide L s)
    (fun i j => SFLean.Full.Operators.representative N L X i j/s.val)
def dilationAmplitude (N : ℕ) (s : Length) : ℝ := s.val^(-(3*(N : ℝ)/2))
def scaleFunction (N : ℕ) (L s : Length)
    (f : SFLean.Full.Operators.Configuration N (scaledSide L s) → ℂ) :
    SFLean.Full.Operators.Configuration N L → ℂ :=
  fun X => (dilationAmplitude N s : ℂ)*f (scaleConfig N L s X)
def L2DilationStatement : Prop :=
  ∀ (N : ℕ) (L s : Length)
    (f : SFLean.Full.Operators.Configuration N (scaledSide L s) → ℂ),
    Measurable f → MemLp f 2 (SFLean.Full.Operators.torusLaw N (scaledSide L s)) →
      MemLp (scaleFunction N L s f) 2 (SFLean.Full.Operators.torusLaw N L) ∧
      eLpNorm (scaleFunction N L s f) 2 (SFLean.Full.Operators.torusLaw N L) =
        eLpNorm f 2 (SFLean.Full.Operators.torusLaw N (scaledSide L s))
def JetScaling (N : ℕ) (L s : Length)
    (u : SFLean.Full.Operators.TorusJet N (scaledSide L s))
    (v : SFLean.Full.Operators.TorusJet N L) : Prop :=
  (∀ᵐ X ∂SFLean.Full.Operators.torusLaw N L,
    SFLean.Full.Operators.scalar v X =
      (dilationAmplitude N s : ℂ)*SFLean.Full.Operators.scalar u (scaleConfig N L s X)) ∧
  ∀ j, ∀ᵐ X ∂SFLean.Full.Operators.torusLaw N L,
    SFLean.Full.Operators.gradient v j X = (dilationAmplitude N s/s.val : ℂ)*
      SFLean.Full.Operators.gradient u j (scaleConfig N L s X)
def SmoothDilationStatement : Prop :=
  L2DilationStatement → ∀ (N : ℕ) (L s : Length) (a : ℝ), 0 < a →
    (∀ u ∈ SFLean.Full.Operators.torusSmoothJets N (scaledSide L s) (a/s.val),
      ∃ v ∈ SFLean.Full.Operators.torusSmoothJets N L a, JetScaling N L s u v) ∧
    (∀ v ∈ SFLean.Full.Operators.torusSmoothJets N L a,
      ∃ u ∈ SFLean.Full.Operators.torusSmoothJets N (scaledSide L s) (a/s.val), JetScaling N L s u v)
def ClosureDilationStatement : Prop :=
  L2DilationStatement → SmoothDilationStatement → ∀ (N : ℕ) (L s : Length) (a : ℝ), 0 < a →
    (∀ u ∈ SFLean.Full.Operators.torusFormDomain N (scaledSide L s) (a/s.val),
      ∃ v ∈ SFLean.Full.Operators.torusFormDomain N L a, JetScaling N L s u v) ∧
    (∀ v ∈ SFLean.Full.Operators.torusFormDomain N L a,
      ∃ u ∈ SFLean.Full.Operators.torusFormDomain N (scaledSide L s) (a/s.val), JetScaling N L s u v)
def TwistedFormDilationStatement : Prop :=
  L2DilationStatement → ∀ (N : ℕ) (L s : Length) (a : ℝ), 0 < a →
    ∀ u ∈ SFLean.Full.Operators.torusFormDomain N (scaledSide L s) (a/s.val),
    ∀ v ∈ SFLean.Full.Operators.torusFormDomain N L a, JetScaling N L s u v →
    ∀ θ : R3, SFLean.Full.Operators.twisted θ v = s.val⁻¹^2*SFLean.Full.Operators.twisted θ u
def SpectralDilation : Prop :=
  ∀ (N : ℕ) (L s : Length) (a : ℝ), 0 < N → 0 < a → configurationNonempty N L.val a →
    ∀ θ : R3, ∀ k : ℕ,
      SFLean.Full.Operators.minmax SFLean.Full.Operators.scalar
        (SFLean.Full.Operators.torusFormDomain N L a) (SFLean.Full.Operators.twisted θ) k =
      (s.val⁻¹^2 : ℝ)*SFLean.Full.Operators.minmax SFLean.Full.Operators.scalar
        (SFLean.Full.Operators.torusFormDomain N (scaledSide L s) (a/s.val))
        (SFLean.Full.Operators.twisted θ) k
def MinmaxDilationStatement : Prop :=
  L2DilationStatement → SmoothDilationStatement → ClosureDilationStatement →
    TwistedFormDilationStatement → SpectralDilation
def HeatDilationStatement : Prop :=
  SFLean.Full.Operators.TorusHeatTraceStatement → SpectralDilation → FreeEnergyDilationStatement

theorem assemble_free_energy_dilation (htrace : SFLean.Full.Operators.TorusHeatTraceStatement)
    (hL2 : L2DilationStatement) (hsmooth : SmoothDilationStatement)
    (hclosure : ClosureDilationStatement) (hform : TwistedFormDilationStatement)
    (hminmax : MinmaxDilationStatement) (hheat : HeatDilationStatement) : FreeEnergyDilationStatement :=
  hheat htrace (hminmax hL2 hsmooth hclosure hform)

end SFLean.Full.Torus
