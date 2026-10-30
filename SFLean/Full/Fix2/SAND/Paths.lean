module

public import SFLean.Full.Thermal.Slab.ColoredTraces
public import SFLean.Full.Fix2.SAND.Dirichlet

@[expose] public section

/-! The finite marked expansion uses the actual bridge, cutoff and trajectory moment. -/
noncomputable section
set_option autoImplicit false
open Classical Set MeasureTheory
open scoped BigOperators ENNReal
namespace SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Time)
namespace S
export SFLean.Full.Thermal.Slab (Spatial KernelConstants Parameters Event Site)
end S

structure PathJob where
  s : S.Spatial
  constants : S.KernelConstants
  q : S.Parameters
  event : S.Event
  sites : Finset S.Site
  lam : ℝ
  nstar : ℕ

namespace PathJob
open SFLean.Full.Thermal.Slab

def geometry (P : PathJob) : ColorGeometry R3 P.q.N (P.nstar + 1) where
  law := positionLaw P.q.geometry P.q.N
  originalRegion := physicalRegion P.q.geometry
  pairAllowed x y := radius P.q < distance P.q.geometry x y
  region n := neighborhood P.q.geometry P.sites n
  cutoff n := cutoff P.q.geometry P.sites n
  weight n := eta P.constants P.q P.event P.lam n
  gap n := gap P.constants P.q n

abbrev law (P : PathJob) := P.geometry.law.restrict (originalAllowed P.geometry)

def Valid (P : PathJob) : Prop :=
  kernelConstantsValid P.constants ∧ basicRanges P.q ∧ alphaWindow P.s P.q ∧ scaleRanges P.s P.q ∧
    P.constants.floor P.q.t ≤ density P.q ∧ P.sites.Nonempty ∧
    latticeSet P.q.geometry P.sites ∧ 0 < P.lam ∧ PositivePartitionStatement P.q

def weight (P : PathJob) (x : Path P.q.N) : ℝ≥0∞ :=
  ∏ i, (1 + ENNReal.ofReal (Real.exp (P.lam * visitsTo P.q.geometry P.sites (particle x i)) - 1) *
    if pathEvent P.s P.q P.event (particle x i) ∧ exitCount (particle x i) ≤ P.nstar
      then 1 else 0)

def testedENN (P : PathJob) (x y : Configuration R3 P.q.N) : ℝ≥0∞ :=
  ∫⁻ w in survival P.q.geometry P.q.N (radius P.q), P.weight w
    ∂freeBridge P.q.geometry P.q.N (delta P.q) x y

def tested (P : PathJob) (x y : Configuration R3 P.q.N) : ℝ := (P.testedENN x y).toReal

def outer (P : PathJob) (x y : Configuration R3 P.q.N) : ℝ :=
  (symmetricKernel P.q.geometry P.q.N (radius P.q) (beta P.q - delta P.q) x y).toReal

/-- Independent bridges retain collisions only between original colors. -/
def sectorENN (P : PathJob) (t : ℝ) (σ : Assignment P.q.N (P.nstar + 1))
    (x y : Configuration R3 P.q.N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t * sectorGap P.geometry σ)) *
    (Measure.pi (fun i : Fin P.q.N => freeBridge P.q.geometry 1
      (kineticCoefficient 3 σ i * t) (fun _ => x i) (fun _ => y i)))
      {w | ∀ u : Time, (fun i => canonical P.q.geometry (w i u 0)) ∈ colorAllowed P.geometry σ}

def sector (P : PathJob) (t : ℝ) (σ : Assignment P.q.N (P.nstar + 1))
    (x y : Configuration R3 P.q.N) : ℝ := (P.sectorENN t σ x y).toReal

def colored (P : PathJob) := expandedColorKernel P.geometry (P.sector (delta P.q))

def moment (P : PathJob) : ℝ := (truncatedMoment P.s P.q P.event P.sites P.lam P.nstar).toReal

def partitionReal (P : PathJob) : ℝ := (partition P.q).toReal

/-- Finiteness is required before converting the nonnegative path kernels to real kernels. -/
def KernelFinite (P : PathJob) : Prop :=
  (∀ᵐ xy ∂P.law.prod P.law, P.testedENN xy.1 xy.2 ≠ ⊤) ∧
    (∀ᵐ xy ∂P.law.prod P.law, symmetricKernel P.q.geometry P.q.N (radius P.q)
      (beta P.q - delta P.q) xy.1 xy.2 ≠ ⊤) ∧
    ∀ σ, ∀ᵐ xy ∂P.law.prod P.law, P.sectorENN (delta P.q) σ xy.1 xy.2 ≠ ⊤

end PathJob
open SFLean.Full.Thermal.Slab (MarkedKernelStatement truncatedMoment delta)

def PathKernelFinitenessStatementV2 (P : PathJob) : Prop :=
  P.Valid → P.KernelFinite

theorem pathColorCoefficientCancellation (P : PathJob) (ht : 0 < delta P.q)
    (n : Fin (P.nstar + 1)) :
    P.geometry.weight n * Real.exp (-delta P.q * P.geometry.gap n) =
      SFLean.Full.Thermal.Slab.ell P.constants P.q P.event P.lam n := by
  exact colorCoefficientCancellation
    (SFLean.Full.Thermal.Slab.ell P.constants P.q P.event P.lam n) P.constants.m0 (delta P.q) ht n

/-- This node has fixed marked-path and color kernels; the single-path estimate is explicit. -/
def MarkedColorDominationStatementV2 (P : PathJob) : Prop :=
  P.Valid → P.KernelFinite → MarkedKernelStatement P.s P.constants →
    LabelledDominationStatement P.law P.tested P.colored

/-- A kernel may replace the fixed expansion only after an equality under the labelled law. -/
def LabelledDominationStatementV2 (P : PathJob) : Prop :=
  MarkedColorDominationStatementV2 P → P.Valid → P.KernelFinite →
    MarkedKernelStatement P.s P.constants →
    ∀ colored : Configuration R3 P.q.N → Configuration R3 P.q.N → ℝ,
      (∀ᵐ xy ∂P.law.prod P.law, colored xy.1 xy.2 = P.colored xy.1 xy.2) →
        LabelledDominationStatement P.law P.tested colored

theorem labelledDominationV2 (P : PathJob) : LabelledDominationStatementV2 P := by
  intro hmarked hP hfinite hsingle colored hcolored
  filter_upwards [hmarked hP hfinite hsingle, hcolored] with xy hle heq
  simpa only [heq] using hle

/-- The outer kernel is the actual permutation average of killed bridges. -/
def OuterKernelNonnegativeStatementV2 (P : PathJob) : Prop :=
  OuterKernelNonnegativeStatement P.law P.outer

theorem outerKernelNonnegativeV2 (P : PathJob) : OuterKernelNonnegativeStatementV2 P := by
  exact Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)

/-- The moment is the actual purified-law truncated integral and the denominator its partition. -/
def KernelMomentIdentityStatementV2 (P : PathJob) : Prop :=
  P.Valid → P.KernelFinite →
    0 < P.partitionReal ∧
    truncatedMoment P.s P.q P.event P.sites P.lam P.nstar ≠ ⊤ ∧
    KernelMomentIdentityStatement P.law P.outer P.tested P.moment P.partitionReal

def pathCharts (P : PathJob) : FlatCharts R3 3 where
  project := SFLean.Full.Thermal.Slab.canonical P.q.geometry
  representative := id
  cell := Set.univ

/-- Fixed periodic or Euclidean pullbacks determine the sector smooth tests. -/
def PathDirichletLinked (P : PathJob)
    {J : Assignment P.q.N (P.nstar + 1) → Type}
    (K : ∀ σ, Hamiltonian (SectorSpace P.geometry σ) (J σ)) : Prop :=
  (∀ σ, HeatRegular (K σ)) ∧
    ∃ grad : ∀ σ, SectorSpace P.geometry σ → (Fin P.q.N × Fin 3) → SectorSpace P.geometry σ,
      SectorHamiltonianIdentificationStatement P.geometry 3
        (sectorSmoothCore P.geometry (pathCharts P)) K grad

/-- The application constructs its periodic-representative or Euclidean sector operators. -/
def PathSectorConstructionStatementV2 (P : PathJob) : Prop :=
  P.Valid → ∃ D : SectorData (d := 3) P.geometry, PathDirichletLinked P D.K

/-- The explicit bridge sector kernel is identified with the linked spectral heat. -/
def CanonicalSectorHeatBindingStatementV2 (P : PathJob)
    {J : Assignment P.q.N (P.nstar + 1) → Type}
    (K : ∀ σ, Hamiltonian (SectorSpace P.geometry σ) (J σ)) : Prop :=
  P.Valid → PathDirichletLinked P K →
    (∀ σ (t : ℝ), 0 < t → ∀ᵐ xy ∂(P.geometry.law.restrict (colorAllowed P.geometry σ)).prod
      (P.geometry.law.restrict (colorAllowed P.geometry σ)), P.sectorENN t σ xy.1 xy.2 ≠ ⊤) →
    (∀ σ (t : ℝ), 0 < t → RealKernelRepresents
      (P.geometry.law.restrict (colorAllowed P.geometry σ)) (heat (K σ) t) (P.sector t σ))

theorem pathSectorKernelConstructionV2 (P : PathJob) (hP : P.Valid)
    (hconstruction : PathSectorConstructionStatementV2 P)
    (hfinite : ∀ σ (t : ℝ), 0 < t → ∀ᵐ xy ∂(P.geometry.law.restrict (colorAllowed P.geometry σ)).prod
      (P.geometry.law.restrict (colorAllowed P.geometry σ)), P.sectorENN t σ xy.1 xy.2 ≠ ⊤)
    (hbinding : ∀ D : SectorData (d := 3) P.geometry,
      CanonicalSectorHeatBindingStatementV2 P D.K) :
    ∃ D : SectorData (d := 3) P.geometry, PathDirichletLinked P D.K ∧
      ∀ t : ℝ, 0 < t → SectorHeatKernelStatement P.geometry D.K t (P.sector t) := by
  obtain ⟨D, hD⟩ := hconstruction hP
  exact ⟨D, hD, fun t ht σ => hbinding D hP hD hfinite σ t ht⟩

/-- A spectral-kernel identification is an application input, never inferred from finiteness. -/
theorem colorKernelExpansionV2 (P : PathJob)
    {J : Assignment P.q.N (P.nstar + 1) → Type}
    (L : Hamiltonian (ColoredLabelled P.geometry) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (SectorSpace P.geometry σ) (J σ))
    (V : OriginalLabelled P.geometry →L[ℂ] ColoredLabelled P.geometry)
    (hP : P.Valid) (hDirichlet : PathDirichletLinked P K)
    (hfinite : ∀ σ (t : ℝ), 0 < t → ∀ᵐ xy ∂(P.geometry.law.restrict (colorAllowed P.geometry σ)).prod
      (P.geometry.law.restrict (colorAllowed P.geometry σ)), P.sectorENN t σ xy.1 xy.2 ≠ ⊤)
    (hbinding : CanonicalSectorHeatBindingStatementV2 P K)
    (hexpand : ColorKernelExpansionStatement P.geometry L K V (delta P.q) (P.sector (delta P.q)))
    (hsfinite : SFinite P.geometry.law) (hB : ColorBounds P.geometry)
    (hV : ColorMapFormula P.geometry V) (ht : 0 < delta P.q)
    (hforms : SectorFormRealization P.geometry L K) (hL : HeatRegular L)
    (hK : ∀ σ, HeatRegular (K σ)) (hsum : DirectSumHeatStatement P.geometry L K) :
    RealKernelRepresents P.law (V.adjoint.comp ((heat L (delta P.q)).comp V)) P.colored := by
  exact hexpand hsfinite hB hV ht hforms hL hK hsum (fun σ => hbinding hP hDirichlet hfinite σ _ ht)

end SFLean.Full.Fix2.SAND
