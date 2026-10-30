module

public import SFLean.Full.NCRI.SupplyAssembly
public import SFLean.Statements.SkeletonB.Surgery

@[expose] public section

/-! Data-only interfaces to the generic Chapter 5–9 packages.
The source/target row laws are exact conditional mixtures; rates remain in the outer law.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

abbrev RowEnvironment (N : ℕ) := Move N × ℕ
def rowStart {N : ℕ} (e : RowEnvironment N) : R3 :=
  source e.1 0 (routeLabel e.1 e.2)
def rowEnd {N : ℕ} (side : Bool) (e : RowEnvironment N) : R3 :=
  (if side then destination e.1 else source e.1) 1 (routeLabel e.1 e.2)
def rowSum {N : ℕ} (side : Bool) (f : R3 × Path → ℝ) (r : Move N) : ℝ :=
  ∑ k ∈ Finset.range (routeLength r),
    f (source r 0 (routeLabel r k),
      particle (if side then destination r else source r) (routeLabel r k))
structure RowMixture (N : ℕ) where
  outer : Measure (RowEnvironment N)
  conditional : ProbabilityTheory.Kernel (RowEnvironment N) Path
  raw : ProbabilityTheory.Kernel (RowEnvironment N) Path

def rowRegular {N : ℕ} (R : RowMixture N) (side : Bool) (δ : Duration) (zminus : ℝ) : Prop :=
  IsFiniteMeasure R.outer ∧ ProbabilityTheory.IsMarkovKernel R.conditional ∧
  Measurable (fun p : RowEnvironment N × Path => |bridgeArea (rowStart p.1) p.2|) ∧
  ∀ᵐ e ∂R.outer, dist (rowStart e) (rowEnd side e) ≤ 40 ∧
    R.raw e ≤ bridgeMeasure δ (rowStart e) (rowEnd side e) ∧
    R.raw e univ ≠ ⊤ ∧ zminus/2 ≤ (R.raw e univ).toReal ∧
    R.conditional e = normalize (R.raw e)

def rowIdentity {N : ℕ} (M : Measure (Move N)) (R : RowMixture N) (side : Bool) : Prop :=
  (R.outer univ).toReal = ∫ r, lengthReal r ∂M ∧
  ∀ f : R3 × Path → ℝ,
    Integrable (fun p : RowEnvironment N × Path => f (rowStart p.1,p.2))
      (R.outer.compProd R.conditional) →
    Integrable (rowSum side f) M ∧
    (∫ r, rowSum side f r ∂M) =
      ∫ p, f (rowStart p.1,p.2) ∂R.outer.compProd R.conditional

def sameCuts {N : ℕ} (x y : ConfigurationPath N) : Prop :=
  (∃ π : Equiv.Perm (Fin N), ∀ i, x 0 i = y 0 (π i)) ∧
  (∃ π : Equiv.Perm (Fin N), ∀ i, x 1 i = y 1 (π i))

structure MarkedSlab (N : ℕ) where
  model : SFLean.SkeletonB.SurgeryModel
  project : model.X → ConfigurationPath N
  moves : Measure (Move N)
  sourceRows : RowMixture N
  targetRows : RowMixture N
  routes : SFLean.SkeletonB.RouteConstants
  p : ℝ
  px : ℝ
  lambda : ℝ
  epsilon : ℝ
  reconstruction : ℝ

def markedObservable {N : ℕ} (W : MarkedSlab N) : W.model.X → ℝ :=
  fun x => slabArea (W.project x)
def markedGain {N : ℕ} (W : MarkedSlab N) : ℝ :=
  SFLean.Variance.meanGain W.model.μ W.model.Q (markedObservable W)

def markedPhysical {N : ℕ} (W : MarkedSlab N) (Ω : Set R3) (L : Length)
    (r : ℝ) (T : Temperature) (δ : Duration) : Prop :=
  IsProbabilityMeasure W.model.μ ∧ ProbabilityTheory.IsMarkovKernel W.model.Q ∧
  Measurable W.project ∧ W.model.μ.map W.project = slabLaw Ω N L r T δ ∧
  MemLp (markedObservable W) 2 W.model.μ ∧
  (∀ᵐ p ∂W.model.μ.compProd W.model.Q, sameCuts (W.project p.1) (W.project p.2)) ∧
  W.moves.map (fun m => (source m,destination m)) =
    (W.model.μ.compProd W.model.averageAccepted).map (fun p => (W.project p.1,W.project p.2)) ∧
  W.moves univ = ∫⁻ x, W.model.averageAccepted x univ ∂W.model.μ ∧
  W.moves univ ≤ 1 ∧
  (∀ᵐ m ∂W.moves, validMove m ∧ hasArea (source m) ∧ hasArea (destination m)) ∧
  Integrable routeArea W.moves ∧ Integrable lengthReal W.moves

def markedInput {N : ℕ} (W : MarkedSlab N) (H : ℕ) (D Csharp : ℝ) : Prop :=
  0 ≤ W.routes.Cch ∧ SFLean.SkeletonB.SurgeryInput W.model W.routes H
    W.p W.px W.lambda W.epsilon W.reconstruction ∧
  W.routes.Cacc*W.p ≤ 1/2 ∧
  SFLean.SkeletonB.Cstar W.routes W.epsilon W.reconstruction / ((W.model.m : ℝ)*H) +
    (1-1/(W.model.m : ℝ))*SFLean.SkeletonB.Ccross W.routes*(W.model.cmp.ηloc : ℝ)/H ≤
      Csharp*D ^ (-(1/4) : ℝ)/(H : ℝ)

def markedRouteBounds {N : ℕ} (W : MarkedSlab N) (H : ℕ) : Prop :=
  ∀ᵐ r ∂W.moves, ((H/64 : ℕ) : ℝ)^2/250 ≤ routeArea r ∧
    lengthReal r ≤ 124*((H/64 : ℕ) : ℝ)

def GenericSurgeryStatement : Prop :=
  ∀ S : SFLean.SkeletonB.SurgeryModel, SFLean.SkeletonB.ThmSurgeryStatementV2 S

def MarkedGainIdentityStatement : Prop :=
  ∀ (N : ℕ) (W : MarkedSlab N) (Ω : Set R3) (L : Length) (r : ℝ)
    (T : Temperature) (δ : Duration) (H : ℕ) (D Csharp : ℝ),
    markedPhysical W Ω L r T δ → markedInput W H D Csharp →
    SFLean.SkeletonB.SurgeryPart1Holds W.model W.routes H W.epsilon W.reconstruction →
    Integrable increment W.moves ∧ markedGain W = ∫ m, increment m ∂W.moves

/-- The actual unordered cuts are preserved, and all quantities are those of the physical law. -/
def ContainerSlabHCRStatement : Prop :=
  ∀ (N : ℕ) (W : MarkedSlab N) (Ω : Set R3) (L : Length) (r : ℝ)
    (T : Temperature) (δ : Duration), geometric Ω → 1 ≤ N → 0 < r →
    (configuration Ω N L r).Nonempty → δ.val < T.val⁻¹ →
    markedPhysical W Ω L r T δ →
    W.model.μ.bind W.model.Q ≪ W.model.μ →
    MemLp (fun x => ((W.model.μ.bind W.model.Q).rnDeriv W.model.μ x).toReal) 2 W.model.μ →
    ∀ g h : ℝ, 0 < g → 0 < h → g ≤ markedGain W →
    SFLean.Variance.chiSq (W.model.μ.bind W.model.Q) W.model.μ ≤ ENNReal.ofReal h →
    (⌊T.val⁻¹/δ.val⌋₊ : ℝ)*g^2/h ≤ directionalVariance Ω N L r T e3

theorem row_budget (hConditional : ConditionalAreaStatement) (hMixture : ConditionalMixtureStatement)
    {N : ℕ} (M : Measure (Move N)) (R : RowMixture N) (side : Bool)
    (δ : Duration) (zminus : ℝ) (hz : 0 < zminus)
    (hR : rowRegular R side δ zminus) (hId : rowIdentity M R side)
    (hCB : 0 ≤ conditionalAreaConstant δ.val zminus) :
    Integrable (rowSum side (fun p => |bridgeArea p.1 p.2|)) M ∧
      (∫ r, rowSum side (fun p => |bridgeArea p.1 p.2|) r ∂M) ≤
        conditionalAreaConstant δ.val zminus*(∫ r, lengthReal r ∂M) := by
  have hrows : ∀ᵐ e ∂R.outer,
      Integrable (fun w => |bridgeArea (rowStart e) w|) (R.conditional e) ∧
      (∫ w, |bridgeArea (rowStart e) w| ∂R.conditional e) ≤
        conditionalAreaConstant δ.val zminus := by
    filter_upwards [hR.2.2.2] with e he
    obtain ⟨hd, hdom, hfin, hmass, heq⟩ := he
    rw [heq]
    exact (hConditional δ (rowStart e) (rowEnd side e) zminus (R.raw e)
      hz hd hdom hfin hmass).2
  obtain ⟨hi, hb⟩ := hMixture R.outer R.conditional rowStart
    (conditionalAreaConstant δ.val zminus) hR.1 hR.2.1 hCB hR.2.2.1 hrows
  obtain ⟨hSum, hEq⟩ := hId.2 (fun p => |bridgeArea p.1 p.2|) hi
  rw [hId.1] at hb
  exact ⟨hSum, hEq.le.trans hb⟩

end SFLean.Full.NCRI
