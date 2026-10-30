module

public import SFLean.Full.Contrib.CC01.Model.Leaves
public import SFLean.Full.Contrib.CC01.Model.Numerics
public import SFLean.Full.Contrib.CC01.Model.Rows
public import SFLean.Full.Contrib.CC01.NCRI.AreaClosure

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical
namespace SFLean.Full.Contrib.CC01.Model
open SFLean.Full.NCRI

theorem matching (F : Family) (hProjection : ProjectionStatement F)
    (hBorel : BorelCodingStatement F) (hRows : RowCodingStatement F)
    (hFiber : FiberBorelStatement F) (hMass : FiberMassStatement F)
    (hConditional : ConditionalMatchingStatement F) (hMarkov : ConditionalMarkovStatement F)
    (hConcentrate : ConditionalConcentrationStatement F)
    (hCompose : ConditionalCompositionStatement F) (hGeom : CellGeometryStatement F)
    (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    (base d (F d)).MatchingLaws := by
  let S := base d (F d)
  obtain ⟨hp, hproj⟩ := hProjection hLocal d hd
  obtain ⟨hμ, _⟩ := physical_moments d hd S (F d).project hp hproj
  obtain ⟨hMF, hC, hE, hX, hP, hexp⟩ := hBorel hLocal d hd
  obtain ⟨hIJ, hrows, _⟩ := hRows hLocal d hd
  have hν : IsProbabilityMeasure S.ν := by
    change IsProbabilityMeasure (S.μ.map S.exposed)
    exact (Measure.isProbabilityMeasure_map_iff hexp.aemeasurable).2 hμ
  have hs := d.standing hd
  have hm : 1 ≤ S.m := hs.2.2.2.2.2.2.2.2.2.1
  have hgroup := group_bounds _ _ hd.1.1.1
  refine ⟨hMF, hC, hE, hX, hP, hν, hμ, hexp, rfl, hMarkov hLocal d hd,
    ⟨hConcentrate hLocal d hd, hCompose hLocal d hd⟩,
    hm, hgroup.1, hgroup.2.1, (hGeom hLocal d hd).1, ?_, hrows, ?_⟩
  · intro E
    have hf := hFiber hLocal d hd E
    exact ⟨hIJ E, hf.1, hf.2.1, hf.2.2.1,
      fun i k _ => hf.2.2.2.1 i k, fun i k _ => hf.2.2.2.2 i k⟩
  · filter_upwards [hMass hLocal d hd, hConditional hLocal d hd] with E hm hc
    exact ⟨⟨hFiber hLocal d hd E, hm.1, hm.2⟩, hc⟩

theorem analytic (F : Family) (hGeom : CellGeometryStatement F)
    (hDistant : DistantCheckStatement F) (hCross : CrossedMassStatement F)
    (hInsert : InsertionStatement F) (hOpponent : OpponentStatement F)
    (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    (base d (F d)).AnalyticLaws := by
  refine ⟨comparison_mass d hd, by norm_num [base, comparison], (hGeom hLocal d hd).2, ?_⟩
  filter_upwards [hDistant hLocal d hd, hCross hLocal d hd,
    hInsert hLocal d hd, hOpponent hLocal d hd] with E h1 h2 h3 h31
  exact ⟨h1, h2, h3, h31⟩

theorem routing (F : Family) (hBorel : BorelCodingStatement F)
    (hCode : RouteCodingStatement F) (hReject : RouteRejectionStatement F)
    (hMoment : RouteMomentStatement F) (hLocal : Local.PackageStatement)
    (hArea : AreaRouteDictionaryStatement) (d : Context) (hd : d.ready) :
    SFLean.SkeletonB.H5 (base d (F d)) (surgeryConstants d.choices.toRouteChoice) d.H := by
  let S := base d (F d)
  obtain ⟨hsk, henv, hprob, hroute, hlist, hbad, hvuln, hav, hstab⟩ := hCode hLocal hArea d hd
  have hheight : 2^14 ≤ d.H :=
    le_trans hd.1.1.2.2.2.2.2.1 hd.2.2.2.2.1.2.2.1
  have hsource := hd.1.2.2 d.H hheight ⟨fun _ => 0⟩
  obtain ⟨_, _, _, hR, hRc, hκ, hp0, _, _, hpenv, _⟩ := hsource
  refine ⟨hsk, (hBorel hLocal d hd).2.1, henv, hprob, hκ, hp0,
    (fun c hc => (hpenv c hc).1), ?_, ?_, hroute, hlist, hbad, hvuln, hav, hstab,
    fun _ _ => ⟨hReject hLocal d hd, hMoment hLocal d hd⟩⟩
  · change max 123 1 ≤ d.choices.constants.R
    simpa using hR
  · exact hRc

theorem cuts_preserved {N : ℕ} (S : SFLean.SkeletonB.SurgeryModel)
    (project : S.X → ConfigurationPath N)
    (hμ : IsProbabilityMeasure S.μ) (hQ : IsMarkovKernel S.Q)
    (hE : StandardBorelSpace S.Exp) (hexp : Measurable S.exposed)
    (hp : SFLean.Variance.Preserves S.μ S.exposed S.Q)
    (hac : S.μ.bind S.Q ≪ S.μ)
    (hcuts : ∃ G : Set S.X, MeasurableSet G ∧ (∀ᵐ x ∂S.μ, x ∈ G) ∧
      ∀ x ∈ G, ∀ y ∈ G, S.exposed x = S.exposed y → sameCuts (project x) (project y)) :
    ∀ᵐ z ∂S.μ.compProd S.Q, sameCuts (project z.1) (project z.2) := by
  letI := hμ
  letI := hQ
  letI := hE
  obtain ⟨G, hG, hμG, hcut⟩ := hcuts
  have htarget := Measure.ae_ae_of_ae_comp (hac.ae_le hμG)
  have he : ∀ᵐ z ∂S.μ.compProd S.Q,
      S.exposed z.2 = S.exposed z.1 ∧ z.1 ∈ G ∧ z.2 ∈ G := by
    apply Measure.ae_compProd_of_ae_ae
      ((measurableSet_eq_fun (hexp.comp measurable_snd) (hexp.comp measurable_fst)).inter
        ((hG.preimage measurable_fst).inter (hG.preimage measurable_snd)))
    filter_upwards [hp, hμG, htarget] with x hx hxG hyG
    filter_upwards [hx, hyG] with y hy hyG
    exact ⟨hy, hxG, hyG⟩
  exact he.mono fun z hz => hcut z.1 hz.2.1 z.2 hz.2.2 hz.1.symm

/-- Every displayed residual concerns the same supplied family of data. -/
theorem model_bridge_from_fields (F : Family)
    (hProjection : ProjectionStatement F) (hBorel : BorelCodingStatement F)
    (hRows : RowCodingStatement F) (hFiber : FiberBorelStatement F)
    (hMass : FiberMassStatement F) (hConditional : ConditionalMatchingStatement F)
    (hMarkov : ConditionalMarkovStatement F) (hConcentrate : ConditionalConcentrationStatement F)
    (hCompose : ConditionalCompositionStatement F) (hGeom : CellGeometryStatement F)
    (hDistant : DistantCheckStatement F) (hCross : CrossedMassStatement F)
    (hInsert : InsertionStatement F) (hOpponent : OpponentStatement F)
    (hSingle : SingleVulnerableStatement F) (hPair : PairVulnerableStatement F)
    (hRoute : RouteCodingStatement F) (hReject : RouteRejectionStatement F)
    (hMoment : RouteMomentStatement F) (hCuts : CutDictionaryStatement F)
    (hMove : MoveProjectionStatement F) (hSupport : MoveSupportStatement F)
    (hRouteArea : RouteAreaStatement F) (hRowKernel : RowKernelStatement F)
    (hRowRate : RowRateStatement F) (s : Spatial) :
    ContainerModelBridgeStatement s := by
  intro hLocal hArea _hVolume _hShape _hShapeRot _hHeight _hCorner _hCube _hDepth _hPack _hNorm _hL2
  intro c hc Ω hΩ x R hR hball K hv N α T hi
  let d : Context := ⟨s, c, Ω, x, R, K, N, α, T⟩
  have hd : d.ready := ⟨hc, hΩ, hR, hball, hv, hi⟩
  have hmatch := matching F hProjection hBorel hRows hFiber hMass hConditional
    hMarkov hConcentrate hCompose hGeom hLocal d hd
  have hanalytic := analytic F hGeom hDistant hCross hInsert hOpponent hLocal d hd
  have hroute := routing F hBorel hRoute hReject hMoment hLocal hArea d hd
  obtain ⟨hgood, hconstruct⟩ := SFLean.Full.W.LTX074.CanonicalConstructionBridgeStatement_holds
    (base d (F d)) hmatch hanalytic (hRows hLocal d hd).2.2
      (surgeryConstants c.toRouteChoice) d.H hroute
  have hmatch' : (model d (F d)).MatchingLaws := hmatch
  have hana' : (model d (F d)).AnalyticLaws := hanalytic
  have hroute' : SFLean.SkeletonB.H5 (model d (F d))
      (surgeryConstants c.toRouteChoice) d.H := hroute
  obtain ⟨hch, hnum⟩ := surgery_numerics d hd (model d (F d)) rfl rfl rfl rfl
  have hinput : SFLean.SkeletonB.SurgeryInput (model d (F d))
      (surgeryConstants c.toRouteChoice) d.H (groupBase d.spatial c.toGroupChoice)
      (crossBase d.spatial c.toGroupChoice) (lambda0 d.spatial c.toThermalChoice)
      c.epsilon c.reconstruction :=
    ⟨hmatch', hana', hSingle hLocal d hd, hPair hLocal d hd,
      hroute', hgood, hconstruct, hnum⟩
  have hout := SFLean.Full.W.LNX050.GenericSurgeryStatement_holds (model d (F d))
    (surgeryConstants c.toRouteChoice) d.H _ _ _ _ _ hch hinput
  obtain ⟨hp, hlaw⟩ := hProjection hLocal d hd
  obtain ⟨hμ, hL2⟩ := physical_moments d hd (model d (F d)) (F d).project hp hlaw
  have hQ := completed_markov (model d (F d)) hmatch'.2.2.2.2.2.2.2.2.2.2.2.1
    hconstruct hroute'.2.2.2.1
  have hmass := moves_mass (model d (F d)) (F d).project hp (F d).moves (hMove hLocal d hd)
  obtain ⟨hareaI, hlengthI, hrouteBounds⟩ := hRouteArea hLocal hArea d hd
  refine ⟨marked d (F d), ?_, ?_, hrouteBounds, regular_rows F hRowKernel hLocal d hd false,
    regular_rows F hRowKernel hLocal d hd true, hRowRate hLocal d hd false, hRowRate hLocal d hd true⟩
  · exact ⟨hμ, hQ, hp, hlaw, hL2,
      cuts_preserved _ _ hμ hQ (hBorel hLocal d hd).2.2.1
        (hBorel hLocal d hd).2.2.2.2.2 hout.2.2.1 hout.1.1 (hCuts hLocal d hd), hMove hLocal d hd,
      hmass.trans (accepted_mass _ hμ hQ), hmass.le.trans (accepted_mass_le_one _ hμ hQ),
      hSupport hLocal d hd, hareaI, hlengthI⟩
  · refine ⟨hch, hinput, ?_, comparison_bound d hd⟩
    have hr := hc.1.1.1.1
    rcases hr with ⟨_, _, _, _, _, _, _, _, hacc, _, _, hbound, _⟩
    have hb : groupBase d.spatial c.toGroupChoice ≤ c.pmax := by
      unfold groupBase
      have htail := hc.1.1.2.2.1
      have hp1 := hc.1.1.1.1.2.2.2.2.1
      linarith
    exact (mul_le_mul_of_nonneg_left hb hacc).trans hbound

end SFLean.Full.Contrib.CC01.Model
