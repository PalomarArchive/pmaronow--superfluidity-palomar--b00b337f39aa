module

public import SFLean.Full.Routes.GeometryNodes
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Routes

def adaptedBounds {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (F : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) (B : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 ≤ B ∧
  (∀ u v, u ≤ v → v ≤ n → F u ≤ F v) ∧ (∀ u ≤ n, F u ≤ m) ∧
  (∀ u ≤ n, Measurable[F u] (X u) ∧ ∀ ω, 0 ≤ X u ω ∧ X u ω ≤ 1) ∧
  (∀ u ≤ n, ∀ᵐ ω ∂μ,
    condExp (F u) μ (fun z => ∑ v ∈ Finset.Ioc u n, X v z) ω ≤ B)

def orderedMoment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (n r : ℕ) (X : ℕ → Ω → ℝ) : ℝ :=
  ∫ ω, ∑ S ∈ (Finset.range (n+1)).powersetCard r, ∏ u ∈ S, X u ω ∂μ

def orderedIntegrability {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (X : ℕ → Ω → ℝ) : Prop :=
  Integrable (fun ω => ∑ u ∈ Finset.range (n+1), X u ω) μ ∧
    ∀ r, Integrable (fun ω => ∑ S ∈ (Finset.range (n+1)).powersetCard r,
      ∏ u ∈ S, X u ω) μ

def OrderedMomentStepStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) n F X B,
    adaptedBounds μ n F X B → orderedIntegrability μ n X ∧ ∀ r, 1 ≤ r →
      orderedMoment μ n (r+1) X ≤ B * orderedMoment μ n r X

def OrderedFirstMeanStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) n F X B,
    adaptedBounds μ n F X B → orderedIntegrability μ n X ∧ ∀ r, 1 ≤ r →
    orderedMoment μ n r X ≤ B^(r-1) * (∫ ω, ∑ u ∈ Finset.range (n+1), X u ω ∂μ)

def ExpChordProductStatement : Prop :=
  ∀ n (x : ℕ → ℝ) θ, 0 ≤ θ → (∀ u ≤ n, 0 ≤ x u ∧ x u ≤ 1) →
    Real.exp (θ * ∑ u ∈ Finset.range (n+1), x u) ≤
      1 + ∑ r ∈ Finset.Icc 1 (n+1), (Real.exp θ-1)^r *
        ∑ S ∈ (Finset.range (n+1)).powersetCard r, ∏ u ∈ S, x u

def ExcessStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) n F X B θ,
    adaptedBounds μ n F X B → 0 ≤ θ → (Real.exp θ-1)*B < 1 →
    Integrable (fun ω => ∑ u ∈ Finset.range (n+1), X u ω) μ ∧
    Integrable (fun ω => Real.exp (θ * ∑ u ∈ Finset.range (n+1), X u ω)) μ ∧
    (∫ ω, Real.exp (θ * ∑ u ∈ Finset.range (n+1), X u ω) ∂μ) - 1 ≤
      (Real.exp θ-1)/(1-(Real.exp θ-1)*B) *
        (∫ ω, ∑ u ∈ Finset.range (n+1), X u ω ∂μ)

def ExcessSummationStatement : Prop :=
  OrderedFirstMeanStatement → ExpChordProductStatement → ExcessStatement

def NoiseLawStatement : Prop :=
  IsProbabilityMeasure noiseLaw ∧ StandardBorelSpace Noise ∧
  (∀ j l k, Measurable (fun ω : Noise => uniform ω j l k)) ∧
  ∀ j i, Measurable (fun ω : Noise => velocity ω j i)

def VelocityBoundsStatement : Prop :=
  0 < cvel ∧ 0 < cdensity ∧
  ∀ (ω : Noise) j i, Summable (fun l => decay^l * uniform ω j l (i/2^l)) ∧
    |velocity ω j i| ≤ 1/2 ∧
    ∀ s t, |position ω j s-position ω j t| ≤ (Nat.dist s t : ℝ)/2

def FreshBlockStatement : Prop :=
  ∀ u k : ℕ, 1 ≤ k → ∃ l b : ℕ,
    u ≤ b*2^l ∧ (b+1)*2^l ≤ u+k ∧ k ≤ 4*2^l ∧ 2^l ≤ k

def freshAffine (u k l b : ℕ) (j : Fin 2) : Prop :=
  ∃ Y : Noise → ℝ, Measurable Y ∧
    (∀ ω t, Y (Function.update ω (j,l,b) t) = Y ω) ∧
    ∀ ω, position ω j (u+k) = cvel * (2:ℝ)^((3:ℝ)*l/4) * uniform ω j l b + Y ω

def FreshAffineStatement : Prop :=
  ∀ u k l b : ℕ, 1 ≤ k → u ≤ b*2^l → (b+1)*2^l ≤ u+k →
    ∀ j : Fin 2, freshAffine u k l b j

def transverse (s : ℕ) (ω : Noise) : Fin 2 → ℝ := fun j => position ω j s

def DyadicDensityStatement : Prop :=
  ∀ u k : ℕ, 1 ≤ k → ∀ A : Set Noise, MeasurableSet[revealed u] A →
    ∀ E : Set (Fin 2 → ℝ), MeasurableSet E →
    noiseLaw (A ∩ transverse (u+k) ⁻¹' E) ≤
      ENNReal.ofReal (cdensity^2 * (k:ℝ)^(-(3:ℝ)/2)) * noiseLaw A *
        (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) E

def DyadicFloorStatement : Prop :=
  ∀ u k : ℕ, 1 ≤ k → ∀ w : Fin 2 → ℤ,
    ∀ᵐ ω ∂noiseLaw, condExp (revealed u) noiseLaw
      (fun z => if (fun j => ⌊position z j (u+k)/8⌋) = w then (1:ℝ) else 0) ω ≤
        64*cdensity^2 * (k:ℝ)^(-(3:ℝ)/2)

def DyadicPeriodicStatement : Prop :=
  ∀ u k K : ℕ, 1 ≤ k → k ≤ K → ∀ w : Fin 2 → ZMod K,
    ∀ᵐ ω ∂noiseLaw, condExp (revealed u) noiseLaw
      (fun z => if (fun j => (⌊position z j (u+k)⌋ : ZMod K)) = w then (1:ℝ) else 0) ω ≤
        4*cdensity^2 * (k:ℝ)^(-(3:ℝ)/2)

def IndependentPastExtensionStatement : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (ν : Measure Ω), IsProbabilityMeasure ν →
    ∀ u k, 1 ≤ k → ∀ w : Fin 2 → ℤ,
    let F := MeasurableSpace.comap (Prod.fst : Ω × Noise → Ω) m ⊔
      MeasurableSpace.comap (Prod.snd : Ω × Noise → Noise) (revealed u)
    ∀ᵐ ω ∂ν.prod noiseLaw, condExp F (ν.prod noiseLaw)
      (fun z => if (fun j => ⌊position z.2 j (u+k)/8⌋) = w then (1:ℝ) else 0) ω ≤
        64*cdensity^2 * (k:ℝ)^(-(3:ℝ)/2)

def SeedLawsStatement : Prop :=
  letI : (K : ℕ) → MeasurableSpace (List (Cell K)) := fun _ => ⊤
  (∀ K, 20 ≤ K → IsProbabilityMeasure (windingLaw K) ∧ StandardBorelSpace (WindingSeed K) ∧
    Measurable (winding K)) ∧
  (∀ H, 2^14 ≤ H → IsProbabilityMeasure (areaLaw H) ∧ StandardBorelSpace (AreaSeed H) ∧
    ∀ x, Measurable (polygon H x))

structure TestData (Ω : Type) where
  horizon : ℕ
  past : ℕ → MeasurableSpace Ω
  hard : ℕ → Ω → ℝ
  soft : ℕ → Ω → ℝ

def hardTest {K : ℕ} (R : ℕ) (P : List (Cell K)) (x : Cell K) : ℝ :=
  (P.filter fun y => dist x y ≤ R).length

def softTest {K : ℕ} (Rc : ℕ) (P : List (Cell K)) (x : Cell K) : ℝ :=
  (P.map fun y => Real.exp (-(dist x y : ℝ)/Rc)).sum

def windingTests (K R Rc : ℕ) : TestData (WindingSeed K × WindingSeed K) where
  horizon := K/2
  past u := MeasurableSpace.comap (fun z : WindingSeed K × WindingSeed K => (z.1.1,z.2))
    inferInstance ⊔ MeasurableSpace.comap (fun z => z.1.2) (revealed u)
  hard u z := (∑ t ∈ ({u,K-u} : Finset ℕ),
    hardTest (R+1) (winding K z.2) (project K (windingBase K z.1 t))) / (6*(2*(R:ℝ)+3))
  soft u z := (∑ t ∈ ({u,K-u} : Finset ℕ),
    softTest Rc (winding K z.2) (project K (windingBase K z.1 t))) / (12*((Rc:ℝ)+1))

def areaTests (H R Rc : ℕ) (x : Vertex) : TestData (AreaSeed H × AreaSeed H) where
  horizon := (H/64)/2
  past u := MeasurableSpace.comap (fun z : AreaSeed H × AreaSeed H => (z.1.1,z.2))
    inferInstance ⊔ ⨆ b : Fin 4, MeasurableSpace.comap (fun z => z.1.2 b) (revealed u)
  hard u z := (∑ b : Fin 4, ∑ s ∈ ({u,H/64-u} : Finset ℕ),
    hardTest (R+3) (polygon H x z.2) (translate (areaRoot H x z.1) (areaBase H z.1 b s))) /
      (80*(2*(R:ℝ)+7))
  soft u z := (∑ b : Fin 4, ∑ s ∈ ({u,H/64-u} : Finset ℕ),
    softTest Rc (polygon H x z.2) (translate (areaRoot H x z.1) (areaBase H z.1 b s))) /
      (160*((Rc:ℝ)+1))

def testDominance {Ω : Type} (T : TestData Ω) (J S : Ω → ℝ) (A : ℝ) : Prop :=
  ∀ ω, J ω ≤ A * ∑ u ∈ Finset.range (T.horizon+1), T.hard u ω ∧
    S ω ≤ A * ∑ u ∈ Finset.range (T.horizon+1), T.soft u ω

def testFuture {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (T : TestData Ω) (B : ℝ) : Prop :=
  adaptedBounds μ T.horizon T.past T.hard B ∧ adaptedBounds μ T.horizon T.past T.soft B

def testFirst {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (T : TestData Ω) (C : ℝ) : Prop :=
  Integrable (fun ω => ∑ u ∈ Finset.range (T.horizon+1), T.hard u ω) μ ∧
  Integrable (fun ω => ∑ u ∈ Finset.range (T.horizon+1), T.soft u ω) μ ∧
  (∫ ω, ∑ u ∈ Finset.range (T.horizon+1), T.hard u ω ∂μ) ≤ C ∧
  (∫ ω, ∑ u ∈ Finset.range (T.horizon+1), T.soft u ω ∂μ) ≤ C

def momentBound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (J S : Ω → ℝ) (κ ξ C scale : ℝ) : Prop :=
  (∫⁻ ω, ENNReal.ofReal (Real.exp (κ*J ω)) ∂μ) ≤ ENNReal.ofReal (1+C/scale) ∧
  (∫⁻ ω, ENNReal.ofReal (Real.exp (ξ*S ω)) ∂μ) ≤ ENNReal.ofReal (1+C/scale)

def WindingTestDominanceStatement : Prop :=
  ∀ R Rc, 1 ≤ Rc → ∃ A : ℝ, 0 < A ∧ ∀ K, 20 ≤ K →
    testDominance (windingTests K R Rc)
      (fun z => encounter R (winding K z.1) (winding K z.2))
      (fun z => softContact Rc (winding K z.1) (winding K z.2)) A

def AreaTestDominanceStatement : Prop :=
  ∀ R Rc, 1 ≤ Rc → ∃ A : ℝ, 0 < A ∧ ∀ H, 2^14 ≤ H → ∀ x,
    testDominance (areaTests H R Rc x)
      (fun z => encounter R (polygon H x z.1) (polygon H x z.2))
      (fun z => softContact Rc (polygon H x z.1) (polygon H x z.2)) A

def WindingTestFutureStatement : Prop :=
  ∀ R Rc, 1 ≤ Rc → ∃ B : ℝ, 0 ≤ B ∧ ∀ K, 20 ≤ K →
    testFuture ((windingLaw K).prod (windingLaw K)) (windingTests K R Rc) B

def AreaTestFutureStatement : Prop :=
  ∀ R Rc, 1 ≤ Rc → ∃ B : ℝ, 0 ≤ B ∧ ∀ H, 2^14 ≤ H → ∀ x,
    testFuture ((areaLaw H).prod (areaLaw H)) (areaTests H R Rc x) B

def WindingRootMeanStatement : Prop :=
  ∀ R Rc, 1 ≤ Rc → ∃ C : ℝ, 0 ≤ C ∧ ∀ K, 20 ≤ K →
    testFirst ((windingLaw K).prod (windingLaw K)) (windingTests K R Rc) (C/K)

def AreaRootMeanStatement : Prop :=
  ∀ R Rc, 1 ≤ Rc → ∃ C : ℝ, 0 ≤ C ∧ ∀ H, 2^14 ≤ H → ∀ x,
    testFirst ((areaLaw H).prod (areaLaw H)) (areaTests H R Rc x) (C/H)

def StatisticsMeasurableStatement : Prop :=
  (∀ K R Rc, 20 ≤ K →
    Measurable (fun z : WindingSeed K × WindingSeed K =>
      (encounter R (winding K z.1) (winding K z.2) : ℝ)) ∧
    Measurable (fun z : WindingSeed K × WindingSeed K =>
      softContact Rc (winding K z.1) (winding K z.2)) ∧
    Measurable (fun z : Finset (Cell K) × (WindingSeed K × WindingSeed K) =>
      overlap Rc z.1 (winding K z.2.1) (winding K z.2.2))) ∧
  (∀ H R Rc, 2^14 ≤ H → ∀ x,
    Measurable (fun z : AreaSeed H × AreaSeed H =>
      (encounter R (polygon H x z.1) (polygon H x z.2) : ℝ)) ∧
    Measurable (fun z : AreaSeed H × AreaSeed H =>
      softContact Rc (polygon H x z.1) (polygon H x z.2)) ∧
    Measurable (fun z : Finset Vertex × (AreaSeed H × AreaSeed H) =>
      overlap Rc z.1 (polygon H x z.2.1) (polygon H x z.2.2)))

def TestTransferStatement : Prop :=
  ExcessStatement → ∀ A B C : ℝ, 0 < A → 0 ≤ B → 0 ≤ C →
    ∃ κ ∈ Set.Ioc (0:ℝ) 1, ∃ D : ℝ, 0 ≤ D ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (T : TestData Ω)
      (J S : Ω → ℝ) (scale : ℝ),
      Measurable J → Measurable S → 0 < scale →
      testDominance T J S A → testFuture μ T B → testFirst μ T (C/scale) →
      momentBound μ J S κ κ D scale

def NominalMomentsStatement : Prop :=
  ∀ R Rc, 1 ≤ Rc → ∃ κ ∈ Set.Ioc (0:ℝ) 1, ∃ ξ ∈ Set.Ioc (0:ℝ) 1,
    ∃ C : ℝ, 0 ≤ C ∧
    (∀ K, 20 ≤ K → momentBound ((windingLaw K).prod (windingLaw K))
      (fun z => encounter R (winding K z.1) (winding K z.2))
      (fun z => softContact Rc (winding K z.1) (winding K z.2)) κ ξ C K) ∧
    (∀ H, 2^14 ≤ H → ∀ x, momentBound ((areaLaw H).prod (areaLaw H))
      (fun z => encounter R (polygon H x z.1) (polygon H x z.2))
      (fun z => softContact Rc (polygon H x z.1) (polygon H x z.2)) κ ξ C H)

end SFLean.Full.Routes
