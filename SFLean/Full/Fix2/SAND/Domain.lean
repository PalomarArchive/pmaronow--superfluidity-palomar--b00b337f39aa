module

public import SFLean.Full.Fix2.SAND.Dirichlet

@[expose] public section

/-! The finite-core estimate now concerns two realizations of the same kinetic geometry. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators
namespace SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich

variable {X : Type} [MeasurableSpace X] [MetricSpace X]
variable {N C d : ℕ} {I : Type} (B : ColorGeometry X N C) (R : FlatCharts X d)

def OriginalDirichletLinked (K₀ : Hamiltonian (OriginalLabelled B) I)
    (grad₀ : OriginalLabelled B → (Fin N × Fin d) → OriginalLabelled B) : Prop :=
  HeatRegular K₀ ∧
    (∀ f, f ∈ formDomain K₀ ↔ ∃ z ∈ closure (smoothCoreAt B R (originalAllowed B)), z none = f) ∧
    (∀ f ∈ formDomain K₀, WithLp.toLp 2 (fun p : Option (Fin N × Fin d) =>
      match p with | none => f | some j => grad₀ f j) ∈
        closure (smoothCoreAt B R (originalAllowed B))) ∧
    ∀ f ∈ formDomain K₀, ∀ g ∈ formDomain K₀,
      formPair K₀ f g = ∑ i, ∑ j, inner ℂ (grad₀ f (i,j)) (grad₀ g (i,j))

def LipschitzCutoffs : Prop :=
  ∀ n, ∃ L : NNReal, LipschitzWith L (fun y : FlatSpace d => B.cutoff n (R.project y))

/-- The estimate is application-specific to the identified kinetic forms and color map. -/
def FiniteCoreColorBoundStatementV2 (c₁ : ℝ) (D : SectorData (d := d) B)
    (K₀ : Hamiltonian (OriginalLabelled B) I)
    (grad₀ : OriginalLabelled B → (Fin N × Fin d) → OriginalLabelled B)
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B) : Prop :=
  GeometricRealization B R → ColorBounds B → PositiveCutoffs B → LipschitzCutoffs B R →
    1 ≤ c₁ → DirichletLinked B R c₁ D → OriginalDirichletLinked B R K₀ grad₀ →
    ColorMapFormula B V → FiniteCoreColorBoundStatement B K₀ D.K V

theorem finiteColorDomainV2 (c₁ : ℝ) (D : SectorData (d := d) B)
    (K₀ : Hamiltonian (OriginalLabelled B) I)
    (grad₀ : OriginalLabelled B → (Fin N × Fin d) → OriginalLabelled B)
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, D.index σ))
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B)
    (hgeometry : GeometricRealization B R) (hB : ColorBounds B)
    (hpositive : PositiveCutoffs B) (hlip : LipschitzCutoffs B R) (hc : 1 ≤ c₁)
    (hD : DirichletLinked B R c₁ D) (h₀ : OriginalDirichletLinked B R K₀ grad₀)
    (hV : ColorMapFormula B V) (hsector : SectorFormRealization B L D.K)
    (hbound : FiniteCoreColorBoundStatementV2 B R c₁ D K₀ grad₀ V)
    (hlocal : LocalColorDomainStatement B K₀ D.K V) :
    FiniteColorDomainStatement B K₀ L V := by
  intro f hf
  exact (hsector.1 (V f)).mpr
    (hlocal (hbound hgeometry hB hpositive hlip hc hD h₀ hV) f hf)

/-- Kernel expansion eliminates the existential kernel witness at positive time. -/
theorem colorKernelExistenceV2 (c₁ : ℝ) (D : SectorData (d := d) B)
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, D.index σ))
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B) (δ : ℝ)
    (hgeometry : GeometricRealization B R) (hB : ColorBounds B) (hc : 1 ≤ c₁)
    (hD : DirichletLinked B R c₁ D) (ht : 0 < δ)
    (hkernel : SectorHeatKernelStatementV2 B R c₁ D)
    (hexpand : ∀ k, ColorKernelExpansionStatement B L D.K V δ k)
    (hsfinite : SFinite B.law) (hV : ColorMapFormula B V)
    (hsector : SectorFormRealization B L D.K) (hL : HeatRegular L)
    (hsum : DirectSumHeatStatement B L D.K) :
    ∃ k, SectorHeatKernelStatement B D.K δ k ∧
      RealKernelRepresents (B.law.restrict (originalAllowed B))
        (V.adjoint.comp ((heat L δ).comp V)) (expandedColorKernel B k) := by
  obtain ⟨k, hk, _⟩ := hkernel hgeometry hB hc hD δ ht
  exact ⟨k, hk, hexpand k hsfinite hB hV ht hsector hL hD.1 hsum hk⟩

/-- The data used downstream are witnesses of the corrected construction node. -/
theorem sectorConstructionV2 (c₁ : ℝ)
    (hgeometry : GeometricRealization B R) (hB : ColorBounds B) (hc : 1 ≤ c₁)
    (hconstruction : SectorHamiltonianIdentificationStatementV2 B R c₁) :
    ∃ D : SectorData (d := d) B,
      (∀ σ, HeatRegular (D.K σ)) ∧
      SectorHamiltonianIdentificationStatement B c₁ (sectorSmoothCore B R) D.K D.grad := by
  exact hconstruction hgeometry hB hc

end SFLean.Full.Fix2.SAND
