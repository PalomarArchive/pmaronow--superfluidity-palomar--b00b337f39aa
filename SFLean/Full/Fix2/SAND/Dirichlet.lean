module

public import SFLean.Full.Thermal.Sandwich.ColoredForms
public import SFLean.Full.Thermal.Sandwich.Kernels
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section

/-! Smooth Dirichlet cores and linked spectral witnesses for the finite color forms. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators Topology ENNReal NNReal
namespace SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich

abbrev FlatSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

def flatLaw (d : ℕ) : Measure (FlatSpace d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.addHaar

/-- Data for Euclidean space or a flat periodic quotient. -/
structure FlatCharts (X : Type) (d : ℕ) where
  project : FlatSpace d → X
  representative : X → FlatSpace d
  cell : Set (FlatSpace d)

variable {X : Type} [MeasurableSpace X] [MetricSpace X]
variable {N C d : ℕ} (B : ColorGeometry X N C) (R : FlatCharts X d)

def GeometricRealization : Prop :=
  Measurable R.project ∧ Measurable R.representative ∧ MeasurableSet R.cell ∧
    (∀ x, R.representative x ∈ R.cell ∧ R.project (R.representative x) = x) ∧
    (∀ y ∈ R.cell, R.representative (R.project y) = y) ∧
    IsLocalHomeomorph R.project ∧
    (∀ u v, R.project u = R.project v → ∃ e : FlatSpace d ≃ᵢ FlatSpace d,
      e u = v ∧ ∀ z, R.project (e z) = R.project z) ∧
    B.law = (Measure.pi (fun _ : Fin N => (flatLaw d).restrict R.cell)).map
      (fun y => fun i => R.project (y i)) ∧
    IsOpen B.originalRegion ∧ (∀ n, IsOpen (B.region n)) ∧
    IsOpen {xy : X × X | B.pairAllowed xy.1 xy.2} ∧
    IsCompact (closure (B.originalRegion ∪ ⋃ n, B.region n))

def liftedDerivative (f : Configuration X N → ℂ) (p : Fin N × Fin d)
    (x : Configuration X N) : ℂ :=
  fderiv ℝ (fun y : Fin N → FlatSpace d => f (fun i => R.project (y i)))
    (fun i => R.representative (x i))
    (Pi.single p.1 (EuclideanSpace.basisFun (Fin d) ℝ p.2))

/-- Labelled smooth tests: there is no particle symmetry requirement in a sector. -/
def smoothCoreAt (S : Set (Configuration X N)) :
    Set (PiLp 2 (fun _ : Option (Fin N × Fin d) => Lp ℂ 2 (B.law.restrict S))) :=
  {z | ∃ f : Configuration X N → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Fin N → FlatSpace d => f (fun i => R.project (y i))) ∧
    HasCompactSupport f ∧ tsupport f ⊆ S ∧
    ∃ hf : MemLp f 2 (B.law.restrict S),
    ∃ hg : ∀ p, MemLp (liftedDerivative R f p) 2 (B.law.restrict S),
      z = WithLp.toLp 2 (fun p => match p with
        | none => hf.toLp f
        | some j => (hg j).toLp (liftedDerivative R f j))}

def sectorSmoothCore (σ : Assignment N C) : Set (SectorJet (d := d) B σ) :=
  smoothCoreAt B R (colorAllowed B σ)

/-- Data only; being the Dirichlet realization is a separate proposition. -/
structure SectorData where
  index : Assignment N C → Type
  K : ∀ σ, Hamiltonian (SectorSpace B σ) (index σ)
  grad : ∀ σ, SectorSpace B σ → (Fin N × Fin d) → SectorSpace B σ

def DirichletLinked (c₁ : ℝ) (D : SectorData (d := d) B) : Prop :=
  (∀ σ, HeatRegular (D.K σ)) ∧
    SectorHamiltonianIdentificationStatement B c₁ (sectorSmoothCore B R) D.K D.grad

/-- The spectral operators and weak gradients are constructed together from the smooth cores. -/
def SectorHamiltonianIdentificationStatementV2 (c₁ : ℝ) : Prop :=
  GeometricRealization B R → ColorBounds B → 1 ≤ c₁ →
    ∃ D : SectorData (d := d) B, DirichletLinked B R c₁ D

/-- The derivative is identified by integration against actual compact smooth tests on the lift. -/
def WeakColorDerivative (da : X → Fin d → ℝ) : Prop :=
  (∃ M : ℝ, ∀ x, |colorLog B x| ≤ M) ∧
  (∃ L : ℝ≥0, LipschitzWith L (fun y : FlatSpace d => colorLog B (R.project y))) ∧
  (∃ M : ℝ, ∀ x j, |da x j| ≤ M) ∧
  ∀ j (φ : FlatSpace d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    Integrable (fun y => colorLog B (R.project y) *
      fderiv ℝ φ y (EuclideanSpace.basisFun (Fin d) ℝ j)) (flatLaw d) ∧
    Integrable (fun y => da (R.project y) j * φ y) (flatLaw d) ∧
    (∫ y, colorLog B (R.project y) *
      fderiv ℝ φ y (EuclideanSpace.basisFun (Fin d) ℝ j) ∂flatLaw d) =
      -(∫ y, da (R.project y) j * φ y ∂flatLaw d)

def SectorLogMultiplier (_D : SectorData (d := d) B)
    (A : ∀ σ, SectorSpace B σ →L[ℂ] SectorSpace B σ) : Prop :=
  ∀ σ, (A σ).IsSymmetric ∧ ∀ f, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
    A σ f x = (totalColorLog B x : ℂ) * f x

/-- A bounded Lipschitz logarithm and its identified weak derivative act on the linked forms. -/
def SectorMultiplierChainRuleStatementV2 (c₁ : ℝ) (D : SectorData (d := d) B)
    (A : ∀ σ, SectorSpace B σ →L[ℂ] SectorSpace B σ)
    (da : X → Fin d → ℝ) : Prop :=
  GeometricRealization B R → ColorBounds B → 1 ≤ c₁ → DirichletLinked B R c₁ D →
    WeakColorDerivative B R da → SectorLogMultiplier B D A →
      SectorMultiplierChainRuleStatement B D.K A D.grad da

theorem sectorProductRuleFromGradientsV2 (c₁ : ℝ) (D : SectorData (d := d) B)
    (A G : ∀ σ, SectorSpace B σ →L[ℂ] SectorSpace B σ) (da : X → Fin d → ℝ)
    (hgeometry : GeometricRealization B R) (hB : ColorBounds B) (hc : 1 ≤ c₁)
    (hD : DirichletLinked B R c₁ D) (hda : WeakColorDerivative B R da)
    (hA : SectorLogMultiplier B D A)
    (hexp : SectorExponentialFormula B A) (hG : SectorGradientFieldFormula B c₁ da G)
    (hchain : SectorMultiplierChainRuleStatementV2 B R c₁ D A da)
    (hproduct : SectorProductRuleFromGradientsStatement B c₁
      (sectorSmoothCore B R) D.K A G D.grad da) :
    ∀ σ, MultiplierProductRule (D.K σ) (A σ) (G σ) := by
  exact hproduct hc hD.2 hexp hG (hchain hgeometry hB hc hD hda hA)

/-- Positive time and a linked real Dirichlet form precede kernel existence. -/
def SectorHeatKernelStatementV2 (c₁ : ℝ) (D : SectorData (d := d) B) : Prop :=
  GeometricRealization B R → ColorBounds B → 1 ≤ c₁ → DirichletLinked B R c₁ D →
    ∀ δ : ℝ, 0 < δ → ∃ k : Assignment N C → Configuration X N → Configuration X N → ℝ,
      SectorHeatKernelStatement B D.K δ k ∧
        ∀ σ, ∀ᵐ xy ∂(B.law.restrict (colorAllowed B σ)).prod
          (B.law.restrict (colorAllowed B σ)), 0 ≤ k σ xy.1 xy.2

end SFLean.Full.Fix2.SAND
