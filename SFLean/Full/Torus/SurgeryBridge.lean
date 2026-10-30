module

public import SFLean.Full.Torus.Parameters
public import SFLean.Statements.SkeletonB.GlobalNodes

@[expose] public section

/-! Concrete-to-global-surgery boundary. Every law and table equality is explicit. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

abbrev ConstructionData (S : SFLean.SkeletonB.SurgeryModel) :=
  Set S.Exp × ((ℕ → ProbabilityTheory.Kernel (S.Skel × S.X) S.X) ×
    ProbabilityTheory.Kernel S.X S.X)
def installConstruction (S : SFLean.SkeletonB.SurgeryModel) (d : ConstructionData S) :
    SFLean.SkeletonB.SurgeryModel :=
  {S with good := d.1, accepted := d.2.1, averageAccepted := d.2.2}
def canonicalConstruction (S : SFLean.SkeletonB.SurgeryModel) : ConstructionData S :=
  Classical.epsilon (fun d => SFLean.SkeletonB.GoodSetLaws (installConstruction S d) ∧
    (installConstruction S d).ConstructionLaws)
def canonicalModel (S : SFLean.SkeletonB.SurgeryModel) : SFLean.SkeletonB.SurgeryModel :=
  installConstruction S (canonicalConstruction S)
structure SurgeryAdapter (p : SlabParams) where
  seed : SFLean.SkeletonB.SurgeryModel
  stateEquiv : Marked p ≃ seed.X
  expEquiv : Exposed p ≃ seed.Exp
  pathEquiv : RowPath p ≃ seed.Path
  cellEquiv : Cell p ≃ seed.Cell
  routeCellEquiv : SFLean.Full.Routes.Cell p.K.val ≃ seed.Cell
  skelEquiv : SFLean.Full.Routes.WindingSeed p.K.val ≃ seed.Skel
def model {p : SlabParams} (A : SurgeryAdapter p) := canonicalModel A.seed
def liftedQ {p : SlabParams} (A : SurgeryAdapter p) : ProbabilityTheory.Kernel (Marked p) (Marked p) :=
  if h : Measurable A.stateEquiv then
    ((model A).Q.comap A.stateEquiv h).map A.stateEquiv.symm else 0
def groupIndex (p : SlabParams) (E : Exposed p) (i : Row p) : ℕ :=
  ((E.2.2.1 (anchor p E i)).entries.idxOf i)/p.M+1
def routeCell (p : SlabParams) (v : Cell p) : SFLean.Full.Routes.Cell p.K.val :=
  ⟨fun j => ((v j).val : ZMod p.K.val)⟩
def StructuralMatching (S : SFLean.SkeletonB.SurgeryModel) : Prop :=
  Countable S.Cell ∧ StandardBorelSpace S.Exp ∧ StandardBorelSpace S.X ∧
  StandardBorelSpace S.Path ∧ Measurable S.exposed ∧
  ProbabilityTheory.IsMarkovKernel S.cond ∧ SFLean.Surgery.GeomLaws S.geom ∧
  (∀ E, Nonempty (S.I E ≃ S.J E) ∧
    (∀ i j, IsFiniteMeasure ((S.fiber E).K i j)) ∧
    (∀ i j, MeasurableSet ((S.fiber E).permitted i j)) ∧
    (∀ i j, (S.fiber E).K i j ((S.fiber E).permitted i j)ᶜ = 0) ∧
    (∀ i k, i ≠ k → MeasurableSet ((S.fiber E).ok i k)) ∧
    (∀ i k, i ≠ k → ∀ ω η, (ω,η) ∈ (S.fiber E).ok i k ↔ (η,ω) ∈ (S.fiber E).ok k i)) ∧
  (∀ E, SFLean.Surgery.RowLaws (S.rows E) ∧
    (∀ i, (S.rows E).grp i ∈ Finset.Icc 1 S.m) ∧ Measurable (S.embed E) ∧
    (∀ y, S.exposed (S.embed E y) = E) ∧
    (∀ x, S.exposed x = E → ∃ y, S.embed E y = x) ∧ Function.Injective (S.embed E))
def EncodingAgreement (c : Choices) (p : SlabParams) (A : SurgeryAdapter p) : Prop :=
  let S := model A
  Measurable A.stateEquiv ∧ Measurable A.stateEquiv.symm ∧
  Measurable A.expEquiv ∧ Measurable A.expEquiv.symm ∧
  Measurable A.pathEquiv ∧ Measurable A.pathEquiv.symm ∧
  Measurable A.skelEquiv ∧ Measurable A.skelEquiv.symm ∧
  S.MeasurableFamilyLaws ∧
  StructuralMatching S ∧
  (∀ x, S.embed (S.exposed x) (S.decode x) = x) ∧
  S.μ = (markedSlab p).map A.stateEquiv ∧ S.ν = (exposedLaw p).map A.expEquiv ∧
  (∀ᵐ z ∂markedSlab p, S.exposed (A.stateEquiv z) = A.expEquiv (expose p z)) ∧
  (∀ᵐ E ∂exposedLaw p, S.cond (A.expEquiv E) = (conditionalKernel p E).map A.stateEquiv) ∧
  S.m = p.m ∧ S.M = p.M ∧ S.mst = threshold c.toGroupChoice ∧
  S.active = Finset.univ.image A.cellEquiv ∧
  (∀ E, (S.rows E).Λact = S.active ∧ (S.rows E).M = p.M ∧
    (S.rows E).mstar = threshold c.toGroupChoice) ∧
  (∀ v w, S.geom.dist (A.cellEquiv v) (A.cellEquiv w) = cellDist p v w ∧
    (S.geom.face (A.cellEquiv v) (A.cellEquiv w) ↔ face p v w)) ∧
  (∀ v, A.routeCellEquiv (routeCell p v) = A.cellEquiv v) ∧
  S.skelLaw = (SFLean.Full.Routes.windingLaw p.K.val).map A.skelEquiv ∧
  (∀ ω, S.router.skelCells (A.skelEquiv ω) =
    (SFLean.Full.Routes.winding p.K.val ω).map A.routeCellEquiv) ∧
  (∀ B : Finset S.Cell, ∀ ω,
    ((S.router.route B (A.skelEquiv ω)).toList.flatMap SFLean.Surgery.Route.cells) =
      ((SFLean.Full.Routes.windingRouter p.K.val {v | A.routeCellEquiv v ∈ B} ω).toList.flatten).map
        A.routeCellEquiv) ∧
  S.cmp.Rint = 123 ∧ S.cmp.Cint = 247^3 ∧ S.cmp.R = c.rc.R ∧ S.cmp.Rc = c.rc.Rc ∧
  (S.cmp.zlo : ℝ) = zminus p ∧ (S.cmp.zhi : ℝ) = zplus p ∧
  (S.cmp.η1 : ℝ) = c.Ct*D p^(-1/4 : ℝ) ∧
  (S.cmp.ηglob : ℝ) = 247^3*p.m*p.M*c.Ct*D p^(-1/4 : ℝ) ∧
  (∀ E, attained p E → S.rowLabels (A.expEquiv E) = (rows p E).image Fin.val ∧
    S.slotLabels (A.expEquiv E) = (slots p E).image Fin.val ∧
    ∀ i ∈ rows p E,
      S.codedAnchor (A.expEquiv E) i.val = A.cellEquiv (anchor p E i) ∧
      S.codedGroup (A.expEquiv E) i.val = groupIndex p E i ∧
      ∀ j ∈ slots p E,
        S.codedAccess (A.expEquiv E) i.val j.val = decide (accessible p E i j) ∧
        S.codedKernel ((A.expEquiv E,i.val),j.val) = (rowKernel p E i j).map A.pathEquiv ∧
        S.codedPermitted (A.expEquiv E) i.val j.val = A.pathEquiv '' permitted p E i j) ∧
  (∀ E, attained p E → ∀ i k ω η,
    (A.pathEquiv ω,A.pathEquiv η) ∈ S.codedCheck (A.expEquiv E) i.val k.val ↔ pass p E i k ω η) ∧
  (∀ z, selected p z → ∀ i, S.matchingCode (A.stateEquiv z) i.val = (z.1.2.1.val i).val ∧
    S.pathsCode (A.stateEquiv z) i.val = A.pathEquiv (pathOf p z.1 i))
def AdapterConstructionStatement : Prop :=
  ∃ A : ∀ c : Choices, ∀ p : SlabParams, SurgeryAdapter p,
    ∀ c, Prepared c → ∀ p, ScaledInput c p → EncodingAgreement c p (A c p)
def MatchingModelBridgeStatement : Prop :=
  SlabLawStatement → TableValidityStatement → PairChecksBorelStatement →
  ∀ c, Prepared c → ∀ p, ScaledInput c p → ∀ A : SurgeryAdapter p,
    EncodingAgreement c p A → (model A).MatchingLaws
def AnalyticModelBridgeStatement : Prop :=
  MassBoundsStatement → SlabInsertionStatement → TableValidityStatement → NearbyRowsStatement →
  ∀ c, Prepared c → ∀ p, ScaledInput c p → ∀ A : SurgeryAdapter p,
    EncodingAgreement c p A → (model A).AnalyticLaws
def RareModelBridgeStatement : Prop :=
  ∀ c, Prepared c → ∀ p, ScaledInput c p → VulnerableAt p c.H c.p1 →
    ∀ A : SurgeryAdapter p, EncodingAgreement c p A →
      (model A).H4 (groupBase c.toGroupChoice) ∧ (model A).H4plus (crossBase c.toGroupChoice)
def RouteModelBridgeStatement : Prop :=
  SFLean.Full.Routes.H5PackageStatement → ∀ c, Prepared c → ∀ p, ScaledInput c p →
    ∀ A : SurgeryAdapter p, EncodingAgreement c p A →
      SFLean.SkeletonB.H5 (model A) (surgeryRC c.toRouteChoice) p.K.val
def SurgeryNumericsBridgeStatement : Prop :=
  ∀ c, Prepared c → ∀ p, ScaledInput c p → ∀ A : SurgeryAdapter p,
    EncodingAgreement c p A →
      0 ≤ (surgeryRC c.toRouteChoice).Cch ∧
      SFLean.SkeletonB.SurgeryNumerics (model A) (surgeryRC c.toRouteChoice) p.K.val
        (groupBase c.toGroupChoice) (crossBase c.toGroupChoice)
        (lambda0 c.toThermalChoice) c.εmax c.crec
def CanonicalConstructionBridgeStatement : Prop :=
  ∀ S : SFLean.SkeletonB.SurgeryModel, S.MatchingLaws → S.AnalyticLaws →
    (∀ x, S.embed (S.exposed x) (S.decode x) = x) →
    ∀ rc K, SFLean.SkeletonB.H5 S rc K →
      SFLean.SkeletonB.GoodSetLaws (canonicalModel S) ∧ (canonicalModel S).ConstructionLaws
def KernelMarkovBridgeStatement : Prop :=
  ∀ c, Prepared c → ∀ p, ScaledInput c p → ∀ A : SurgeryAdapter p,
    EncodingAgreement c p A → (model A).MatchingLaws →
    SFLean.SkeletonB.GoodSetLaws (model A) → (model A).ConstructionLaws →
    SFLean.SkeletonB.H5 (model A) (surgeryRC c.toRouteChoice) p.K.val →
      ProbabilityTheory.IsMarkovKernel (liftedQ A)
def KernelTransportBridgeStatement : Prop :=
  ∀ c, Prepared c → ∀ p, ScaledInput c p → ∀ A : SurgeryAdapter p,
    EncodingAgreement c p A →
    SFLean.SkeletonB.SurgeryPart1Holds (model A) (surgeryRC c.toRouteChoice) p.K.val c.εmax c.crec →
    SFLean.SkeletonB.SurgeryPart3Holds (model A) →
      (markedSlab p).bind (liftedQ A) ≪ markedSlab p ∧
      SFLean.Variance.chiSq ((markedSlab p).bind (liftedQ A)) (markedSlab p) =
        SFLean.Variance.chiSq ((model A).μ.bind (model A).Q) (model A).μ ∧
      SFLean.Variance.Preserves (markedSlab p) (cuts p) (liftedQ A)
def ChiComparisonBridgeStatement : Prop :=
  ∀ c, Prepared c → ∀ p, ScaledInput c p → ∀ A : SurgeryAdapter p,
    EncodingAgreement c p A →
    SFLean.SkeletonB.SurgeryPart1Holds (model A) (surgeryRC c.toRouteChoice) p.K.val c.εmax c.crec →
      SFLean.Variance.chiSq ((model A).μ.bind (model A).Q) (model A).μ ≤
        ENNReal.ofReal (Csharp c.toGroupChoice*D p^(-1/4 : ℝ)/p.K.val)
def MoveEstimates (c : Choices) (p : SlabParams)
    (Q : ProbabilityTheory.Kernel (Marked p) (Marked p)) : Prop :=
  ProbabilityTheory.IsMarkovKernel Q ∧ SFLean.Variance.Preserves (markedSlab p) (cuts p) Q ∧
  (markedSlab p).bind Q ≪ markedSlab p ∧
  SFLean.Variance.chiSq ((markedSlab p).bind Q) (markedSlab p) ≤
    ENNReal.ofReal (Csharp c.toGroupChoice*D p^(-1/4 : ℝ)/p.K.val)

/-- Uses the exact frozen generic Theorem 7.14 V2 as its explicit package target. -/
theorem assemble_surgery_estimates (c : Choices) (hc : Prepared c) (p : SlabParams)
    (hp : ScaledInput c p) (A : SurgeryAdapter p) (ha : EncodingAgreement c p A)
    (hmatching : (model A).MatchingLaws) (hanalytic : (model A).AnalyticLaws)
    (hrare : (model A).H4 (groupBase c.toGroupChoice) ∧ (model A).H4plus (crossBase c.toGroupChoice))
    (hroute : SFLean.SkeletonB.H5 (model A) (surgeryRC c.toRouteChoice) p.K.val)
    (hnum : 0 ≤ (surgeryRC c.toRouteChoice).Cch ∧
      SFLean.SkeletonB.SurgeryNumerics (model A) (surgeryRC c.toRouteChoice) p.K.val
        (groupBase c.toGroupChoice) (crossBase c.toGroupChoice) (lambda0 c.toThermalChoice) c.εmax c.crec)
    (hgood : SFLean.SkeletonB.GoodSetLaws (model A)) (hconstruct : (model A).ConstructionLaws)
    (hsurgery : SFLean.SkeletonB.ThmSurgeryStatementV2 (model A))
    (hmarkov : KernelMarkovBridgeStatement) (htransport : KernelTransportBridgeStatement)
    (hchi : ChiComparisonBridgeStatement) :
    MoveEstimates c p (liftedQ A) ∧
      SFLean.SkeletonB.SurgeryPart2Holds (model A) (surgeryRC c.toRouteChoice) (groupBase c.toGroupChoice) := by
  have hout := hsurgery (surgeryRC c.toRouteChoice) p.K.val
    (groupBase c.toGroupChoice) (crossBase c.toGroupChoice) (lambda0 c.toThermalChoice)
    c.εmax c.crec hnum.1 ⟨hmatching,hanalytic,hrare.1,hrare.2,hroute,hgood,hconstruct,hnum.2⟩
  have ht := htransport c hc p hp A ha hout.1 hout.2.2
  exact ⟨⟨hmarkov c hc p hp A ha hmatching hgood hconstruct hroute,
    ht.2.2,ht.1,ht.2.1.trans_le (hchi c hc p hp A ha hout.1)⟩,hout.2.1⟩

end SFLean.Full.Torus
