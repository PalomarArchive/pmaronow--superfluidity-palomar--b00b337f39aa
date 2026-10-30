module

public import SFLean.Full.Surgery.Assembly
public import SFLean.Full.Fix2.SGL.EnvironmentTransfer

@[expose] public section

/-! Assembly using corrected environment transfer only after extracting the H5 data. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.Fix2.SGL
open SFLean.Full.Surgery
open SFLean.SkeletonB

/-- The remaining global writers' contracts; the fixed-fiber work is already proved. -/
def GlobalLeavesStatementV2 : Prop := ∀ S : SurgeryModel,
  JointKernelStatement S ∧ FiberMixtureStatement S ∧ SameGroupIntegrationStatement S ∧
  EnvironmentTransferStatementV2 S ∧ EndpointMomentsStatement S ∧ GroupGluingStatement S ∧
  OneGroupBoundStatement S ∧ NormalizeGroupsStatement S ∧
  PositiveTonelliStatement S ∧ L2MajorantStatement S ∧ CenteredAbsoluteStatement S ∧
  CenteredAverageStatement S ∧ AbsoluteSectionsStatement S ∧ SignedAverageStatement S ∧
  PairTransportStatement S ∧ CrossFiberEstimateStatement S ∧ CrossEndpointStatement S ∧
  CrossBoundStatement S ∧ GroupExpansionStatement S ∧ PreservationStatement S ∧
  FinalDisintegrationStatement S ∧ AcceptanceMassStatement S ∧ AcceptanceBoundStatement S

theorem assemble_globalV2 (S : SurgeryModel) (h : GlobalLeavesStatementV2)
    (hL : ∀ a, Measurable (Function.uncurry (S.likelihood a)))
    (hD : ∀ a, Measurable (S.groupDensity a)) (hden : Measurable S.density) :
    ThmSurgeryStatementV2 S := by
  obtain ⟨hj,hmix,hsame,henvV2,hend,hglue,hbound,hnorm,hton,hL2,habs,havg,hsect,
    hsigned,hpair,hcrossfiber,hcrossend,hcrossbound,hexpand,hpres,hdis,hmass,hacc⟩ := h S
  intro r K p px lam εmax crec hch hi
  have hrouteData := hi.2.2.2.2.1
  have henv := environmentTransfer_of_H5_data S henvV2
    hrouteData.2.2.1 hrouteData.2.2.2.1
  have hf := fixedFiber S
  have hn := correctedNumerics S
  have hjoint := hj hL hD hden hf
  have hmixture := hmix hjoint hf
  have h6 := hsame hmixture hf
  have h7 : Step7StatementV2 S := by
    intro r K p px lam εmax crec hch hi
    exact (hnorm hglue hbound h6 hend henv hn hjoint hmixture hf
      r K p px lam εmax crec hch hi).1
  have hFub := assemble_crossFubini S hton hL2 habs havg hsect hsigned hjoint h7
  have hcross := hcrossbound hFub hcrossfiber hcrossend hpair hend henv hn hf
  have h8 := hexpand hjoint h7
  have h2 := hacc hmass henv hf
  have h3 := hdis hpres hf hjoint h8
  have h8' := h8 r K p px lam εmax crec hch hi
  have hnormalized := hnorm hglue hbound h6 hend henv hn hjoint hmixture hf
    r K p px lam εmax crec hch hi
  have hc := hcross r K p px lam εmax crec hch hi
  have hmatch := hi.1
  rcases hmatch with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdisint,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  let _ := hμ
  have h5 := hi.2.2.2.2.1
  rcases h5 with ⟨hG,hCell,henvm,hprob,hk,hp0,hpenv,hR,hRc,hRoute,hList,
    hbad,hvuln,h5a,h5c,h5d⟩
  have hconstructed := hjoint hi.1 hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1 hRoute hprob
  let _ := hconstructed.1
  have hac : S.μ.bind S.Q ≪ S.μ := by
    rw [h8'.1]
    exact withDensity_absolutelyContinuous _ _
  have hfinite := h8'.2.2.1
  have hRN := SFLean.Variance.chi_square_api_final.2.2
    (S.μ.bind S.Q) S.μ ((S.μ.bind S.Q).rnDeriv S.μ)
    (Measure.measurable_rnDeriv _ _) (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  have hcount := groupCounting S.m K (Cstar r εmax crec)
    (Ccross r*(S.cmp.ηloc : ℝ))
    (fun a b => ∫ x, CrossProduct S a b x ∂S.μ) hm hi.2.2.2.2.2.2.2.1
    (fun a ha => (hnormalized.2 a ha).2)
    (fun a ha b hb hab => (hc a ha b hb hab).2)
  have hestimate : (SFLean.Variance.chiSq (S.μ.bind S.Q) S.μ).toReal ≤
      Cstar r εmax crec / ((S.m : ℝ)*K) +
        (1-1/(S.m : ℝ))*Ccross r*(S.cmp.ηloc : ℝ)/K := by
    rw [h8'.2.2.2.2]
    simpa only [mul_assoc] using hcount
  exact ⟨⟨hac,hRN.2.1.mp hfinite,hfinite,hestimate⟩,
    h2 r K p px lam εmax crec hi,h3 r K p px lam εmax crec hi⟩

variable {E C P G : Type} [MeasurableSpace E] [MeasurableSpace P]
  [MeasurableSpace G] [DecidableEq C] [MeasurableSpace (Finset C)]
namespace Family
variable (D : Family E C P G)

/-- The construction target is unchanged; its global premise uses V2 transfer. -/
theorem assembleV2
    (hcap : BoundedNormalizeStatement) (hprod : FiniteProductStatement)
    (hcheck : CheckedKernelStatement) (hcode : D.StateCodingStatement)
    (hstratum : D.StratumMeasureStatement) (hpaste : D.PastedMatchingStatement)
    (hnorm : D.NormalizeMatchingStatement) (hdis : D.DisintegrationStatement)
    (hview : D.ViewMatchingStatement) (hmarg : ParametricMarginalStatement)
    (hblock : D.BlockNormalizerStatement) (hact : D.SelectedActionMeasurableStatement)
    (hkern : D.AcceptedKernelStatement) (hin : D.IncomingMeasurableStatement)
    (hout : D.OutgoingMeasurableStatement) (hlike : D.LikelihoodMeasurableStatement)
    (hglobal : GlobalLeavesStatementV2) : D.GlobalTheoremStatement := by
  intro hD han hroute h5a
  obtain ⟨κ,hκ,hmatching⟩ := D.assemble_matching hcap hprod hcheck hcode hstratum
    hpaste hnorm hdis hview hD
  obtain ⟨B,hB,hνB,hgood⟩ := goodFiberSelection (D.view κ ∅ (fun _ => 0))
    (hmatching ∅ (fun _ => 0)) han h5a
  have hg : GoodSetLaws (D.view κ B (fun _ => 0)) := ⟨hB,hνB,hgood⟩
  obtain ⟨q,hq⟩ := hkern hD (hcode hD) hact hmarg hprod hcap hblock hroute
    κ B (hmatching B (fun _ => 0)) hg (fixedFiber _)
  have hmeas := hlike hD (hcode hD) hroute hin hout hblock hmarg hprod hcap κ B q hB
  have hthm := assemble_globalV2 (D.view κ B q) hglobal hmeas.1 hmeas.2.1 hmeas.2.2
  refine ⟨κ,B,q,hκ,hmatching B q,hg,hq,?_⟩
  intro r K p px lam εmax crec hch h4 h4p h5 hnum
  exact hthm r K p px lam εmax crec hch
    ⟨hmatching B q,han,h4,h4p,h5,hg,hq,hnum⟩

end Family
end SFLean.Full.Fix2.SGL
