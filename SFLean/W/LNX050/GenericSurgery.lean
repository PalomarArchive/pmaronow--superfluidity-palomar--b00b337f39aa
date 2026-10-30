module

public import SFLean.Full.NCRI.MarkedData
public import SFLean.Full.Surgery.Assembly
public import SFLean.W.LNX050.Environment
public import SFLean.W.LNX050.Measurable
public import SFLean.W.SGW007.PositiveTonelli
public import SFLean.W.SGW008.Fubini
public import SFLean.W.SGW009.SignedAverage
public import SFLean.W.SGW010.AbsoluteSections
public import SFLean.W.SGW011.PairTransport
public import SFLean.W.SGW011.CrossFiberEstimate
public import SFLean.W.SGW012.CrossEndpoint
public import SFLean.W.SGW012.CrossBound
public import SFLean.W.SGW013.GroupExpansion
public import SFLean.W.SGW013.Preservation
public import SFLean.W.SGW014.Acceptance
public import SFLean.W.SGW014.Disintegration
public import SFLean.W.SGW015.AcceptanceBound
public import SFLean.W.SGW016.FiberMixture
public import SFLean.W.SGW016.SameGroupIntegration
public import SFLean.W.SGW017.EndpointMoments
public import SFLean.W.SGW018.GroupGluing
public import SFLean.W.SGW018.OneGroupBound
public import SFLean.W.SGW019.NormalizeGroups
public import SFLean.W.SGW024.JointKernel

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.LNX050
open SFLean.SkeletonB SFLean.Full.Surgery

theorem surgeryOfMeasurable (S : SurgeryModel) (henv : S.envMeas = ⊤)
    [SFinite S.skelLaw]
    (hL : ∀ a, Measurable (Function.uncurry (S.likelihood a)))
    (hD : ∀ a, Measurable (S.groupDensity a)) (hden : Measurable S.density) :
    ThmSurgeryStatementV2 S := by
  have hf := fixedFiber S
  have hn := correctedNumerics S
  have he := environmentTransfer S henv
  have hj := SFLean.Full.W.SGW024.JointKernelStatement_holds S hL hD hden hf
  have hm := SFLean.Full.W.SGW016.FiberMixtureStatement_holds S hj hf
  have h6 := SFLean.Full.W.SGW016.SameGroupIntegrationStatement_holds S hm hf
  have hend := SFLean.Full.W.SGW017.EndpointMomentsStatement_holds S
  have hglue := SFLean.Full.W.SGW018.GroupGluingStatement_holds S
  have hbound := SFLean.Full.W.SGW018.OneGroupBoundStatement_holds S
  have hnorm := SFLean.Full.W.SGW019.NormalizeGroupsStatement_holds S
  have h7 : Step7StatementV2 S := by
    intro r K p px lam εmax crec hch hi
    exact (hnorm hglue hbound h6 hend he hn hj hm hf
      r K p px lam εmax crec hch hi).1
  have hFub := assemble_crossFubini S
    (SFLean.Full.W.SGW007.PositiveTonelliStatement_holds S)
    (SFLean.Full.W.SGW008.L2MajorantStatement_holds S)
    (SFLean.Full.W.SGW008.CenteredAbsoluteStatement_holds S)
    (SFLean.Full.W.SGW008.CenteredAverageStatement_holds S)
    (SFLean.Full.W.SGW010.AbsoluteSectionsStatement_holds S)
    (SFLean.Full.W.SGW009.SignedAverageStatement_holds S) hj h7
  have hcross := SFLean.Full.W.SGW012.CrossBoundStatement_holds S hFub
    (SFLean.Full.W.SGW011.CrossFiberEstimateStatement_holds S)
    (SFLean.Full.W.SGW012.CrossEndpointStatement_holds S)
    (SFLean.Full.W.SGW011.PairTransportStatement_holds S) hend he hn hf
  have h8 := SFLean.Full.W.SGW013.GroupExpansionStatement_holds S hj h7
  have h2 := SFLean.Full.W.SGW015.AcceptanceBoundStatement_holds S
    (SFLean.Full.W.SGW014.AcceptanceMassStatement_holds S) he hf
  have h3 := SFLean.Full.W.SGW014.FinalDisintegrationStatement_holds S
    (SFLean.Full.W.SGW013.PreservationStatement_holds S) hf hj h8
  intro r K p px lam εmax crec hch hi
  have h8' := h8 r K p px lam εmax crec hch hi
  have hnormalized := hnorm hglue hbound h6 hend he hn hj hm hf
    r K p px lam εmax crec hch hi
  have hc := hcross r K p px lam εmax crec hch hi
  have hmatch := hi.1
  rcases hmatch with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdisint,
    hmg,hM,hmst,hgeom,hlaws,hrows,hae⟩
  letI := hμ
  have h5 := hi.2.2.2.2.1
  rcases h5 with ⟨hG,hCell,henvm,hprob,hk,hp0,hpenv,hR,hRc,hRoute,hList,
    hbad,hvuln,h5a,h5c,h5d⟩
  have hconstructed := hj hi.1 hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1 hRoute hprob
  letI := hconstructed.1
  have hac : S.μ.bind S.Q ≪ S.μ := by
    rw [h8'.1]
    exact withDensity_absolutelyContinuous _ _
  have hfinite := h8'.2.2.1
  have hRN := SFLean.Variance.chi_square_api_final.2.2
    (S.μ.bind S.Q) S.μ ((S.μ.bind S.Q).rnDeriv S.μ)
    (Measure.measurable_rnDeriv _ _) (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  have hcount := groupCounting S.m K (Cstar r εmax crec)
    (Ccross r*(S.cmp.ηloc : ℝ))
    (fun a b => ∫ x, CrossProduct S a b x ∂S.μ) hmg hi.2.2.2.2.2.2.2.1
    (fun a ha => (hnormalized.2 a ha).2)
    (fun a ha b hb hab => (hc a ha b hb hab).2)
  have hestimate : (SFLean.Variance.chiSq (S.μ.bind S.Q) S.μ).toReal ≤
      Cstar r εmax crec / ((S.m : ℝ)*K) +
        (1-1/(S.m : ℝ))*Ccross r*(S.cmp.ηloc : ℝ)/K := by
    rw [h8'.2.2.2.2]
    simpa only [mul_assoc] using hcount
  exact ⟨⟨hac,hRN.2.1.mp hfinite,hfinite,hestimate⟩,
    h2 r K p px lam εmax crec hi,h3 r K p px lam εmax crec hi⟩

theorem GenericSurgeryStatement_holds : SFLean.Full.NCRI.GenericSurgeryStatement := by
  intro S r K p px lam εmax crec hch hi
  have h5 := hi.2.2.2.2.1
  rcases h5 with ⟨hG,hCell,henv,hprob,hk,hp0,hpenv,hR,hRc,hRoute,hList,
    hbad,hvuln,h5a,h5c,h5d⟩
  letI := hprob
  obtain ⟨hL,hD,hden⟩ := likelihoods_measurable S hi.1 hi.2.2.2.2.2.2.1
    hi.2.2.2.2.2.1.1 hRoute
  exact surgeryOfMeasurable S henv hL hD hden r K p px lam εmax crec hch hi

end SFLean.Full.W.LNX050
