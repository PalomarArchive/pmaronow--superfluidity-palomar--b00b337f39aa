module

public import SFLean.W.RESID409S.Charts
public import SFLean.W.RESID307.Transfer
public import SFLean.W.WSFK01.SmoothCore
public import SFLean.W.RESID311.Carrier
public import SFLean.Full.Fix2.MAG.Minmax

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID409S
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

abbrev QuotientJet (q : SUPT.Job) (J : ℕ) :=
  Thermal.Sandwich.SectorJet (d := 3) (labelledGeometry q J) (uncoloured J)

def nativeJet (q : SUPT.Job) (J : ℕ) :
    QuotientJet q J →L[ℂ] Jet (energy q).geometry J :=
  (THW007.jetEquiv (energy q).geometry J).toContinuousLinearMap.comp
    { toLinearMap := Fix2.MAG.jetLinearMap (labelledExtension q J).toContinuousLinearMap
      cont := Fix2.MAG.continuous_mapJet _ }

def quotientJet (q : SUPT.Job) (J : ℕ) :
    Jet (energy q).geometry J →L[ℂ] QuotientJet q J :=
  ({ toLinearMap := Fix2.MAG.jetLinearMap (labelledRestriction q J)
     cont := Fix2.MAG.continuous_mapJet _ } :
    THW007.HilbertJet (energy q).geometry J →L[ℂ] QuotientJet q J).comp
      (THW007.jetEquiv (energy q).geometry J).symm.toContinuousLinearMap

theorem quotient_native (q : SUPT.Job) (J : ℕ) (z : QuotientJet q J) :
    quotientJet q J (nativeJet q J z) = z := by
  change Fix2.MAG.mapJet (labelledRestriction q J)
    ((THW007.jetEquiv (energy q).geometry J).symm
      ((THW007.jetEquiv (energy q).geometry J)
        (Fix2.MAG.mapJet (labelledExtension q J).toContinuousLinearMap z))) = z
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact RESID311.jet_adjoint_left (labelledExtension q J) z

theorem extension_toLp (q : SUPT.Job) (J : ℕ)
    (f : Defs.Paths.Configuration J (SUPT.length q) → ℂ)
    (hf : MemLp f 2 ((labelledGeometry q J).law.restrict
      (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))))
    (hF : MemLp f 2 (labelledGeometry q J).law)
    (hzero : ∀ x ∉ Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J),
      f x = 0) :
    THW003.scalarTransport J (SUPT.length q) (labelledExtension q J (hf.toLp f)) =
      hF.toLp f := by
  change THW003.scalarTransport J (SUPT.length q)
    ((THW003.scalarTransport J (SUPT.length q)).symm
      (Challenge.V2.L2Correspondence.zeroExtension _ _
        (labelledAllowed_measurable q J) (hf.toLp f))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact RESID307.zeroExtension_toLp _ _ (labelledAllowed_measurable q J)
    hf hF (EventuallyEq.rfl) (.of_forall hzero)

theorem core_to_donor (q : SUPT.Job) (J : ℕ) (z : QuotientJet q J)
    (hz : z ∈ Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
      (SUPT.torusCharts (SUPT.length q)) (uncoloured J)) :
    THW003.jetTransport J (SUPT.length q) (nativeJet q J z) ∈
      range (OAI.HardSphere.SmoothTest.jet (N := J) (L := SUPT.length q)
        (a := radius (energy q))) := by
  obtain ⟨f, hs, hc, hsupport, hf, hd, rfl⟩ := hz
  let A := Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J)
  have hf0 (x) (hx : x ∉ A) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hsupport h))
  have hd0 (p : Direction J) (x) (hx : x ∉ A) :
      Fix2.SAND.liftedDerivative (SUPT.torusCharts (SUPT.length q)) f p x = 0 :=
    WSFK01.liftedDerivative_zero_outside f p x (fun h => hx (hsupport h))
  have hfull : MemLp f 2 (labelledGeometry q J).law :=
    WSFK01.memLp_of_restrict_zero _ _ (labelledAllowed_measurable q J) f hf hf0
  have hdfull (p : Direction J) : MemLp
      (Fix2.SAND.liftedDerivative (SUPT.torusCharts (SUPT.length q)) f p) 2
      (labelledGeometry q J).law :=
    WSFK01.memLp_of_restrict_zero _ _ (labelledAllowed_measurable q J) _ (hd p) (hd0 p)
  let D : OAI.HardSphere.SmoothTest J (SUPT.length q) (radius (energy q)) :=
    { toFun := f
      smooth := native_lift_smooth q J f hs
      compact := hc
      support_allowed := (allowed_eq_donor q J) ▸ hsupport
      memLp := hfull
      partial_memLp := fun p => (derivative_eq q J f hs p) ▸ hdfull p }
  refine ⟨D, ?_⟩
  symm
  apply Prod.ext
  · exact extension_toLp q J f hf hfull hf0
  · funext p
    exact (extension_toLp q J _ (hd p) (hdfull p) (hd0 p)).trans
      (MemLp.toLp_congr (hdfull p) (D.partial_memLp p)
        (.of_forall (congrFun (derivative_eq q J f hs p))))

theorem donor_core_preimage (q : SUPT.Job) (J : ℕ)
    (D : OAI.HardSphere.SmoothTest J (SUPT.length q) (radius (energy q))) :
    ∃ z ∈ Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
      (SUPT.torusCharts (SUPT.length q)) (uncoloured J),
      THW003.jetTransport J (SUPT.length q) (nativeJet q J z) = D.jet := by
  have hs := quotient_lift_smooth q J D.toFun D.smooth
  have hf := D.memLp.restrict
    (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))
  have hd (p : Direction J) : MemLp
      (Fix2.SAND.liftedDerivative (SUPT.torusCharts (SUPT.length q)) D.toFun p) 2
      ((labelledGeometry q J).law.restrict
        (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))) := by
    rw [derivative_eq q J D.toFun hs p]
    exact (D.partial_memLp p).restrict _
  let z : QuotientJet q J := Thermal.Sandwich.assembledJet _ _ (hf.toLp D.toFun)
    (fun p => (hd p).toLp _)
  have hz : z ∈ Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
      (SUPT.torusCharts (SUPT.length q)) (uncoloured J) :=
    ⟨D.toFun, hs, D.compact, (allowed_eq_donor q J).symm ▸ D.support_allowed,
      hf, hd, rfl⟩
  refine ⟨z, hz, ?_⟩
  apply Prod.ext
  · exact extension_toLp q J D.toFun hf D.memLp (fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx
        ((allowed_eq_donor q J).symm ▸ D.support_allowed h)))
  · funext p
    have hfull : MemLp
        (Fix2.SAND.liftedDerivative (SUPT.torusCharts (SUPT.length q)) D.toFun p) 2
        (labelledGeometry q J).law := by
      rw [derivative_eq q J D.toFun hs p]
      exact D.partial_memLp p
    exact (extension_toLp q J _ (hd p) hfull (fun x hx =>
      WSFK01.liftedDerivative_zero_outside D.toFun p x (fun h => hx
        ((allowed_eq_donor q J).symm ▸ D.support_allowed h)))).trans
      (MemLp.toLp_congr hfull (D.partial_memLp p)
        (.of_forall (congrFun (derivative_eq q J D.toFun hs p))))

theorem nativeJet_smooth_image (q : SUPT.Job) (J : ℕ) :
    nativeJet q J '' Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
      (SUPT.torusCharts (SUPT.length q)) (uncoloured J) =
      smoothCore (energy q).geometry (radius (energy q)) J univ false := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨D, hD⟩ := core_to_donor q J z hz
    obtain ⟨u, hu, he⟩ := THW003.donor_to_smoothCore D
    exact (THW003.jetTransport J (SUPT.length q)).injective (he.trans hD) ▸ hu
  · intro u hu
    obtain ⟨D, hD⟩ := THW003.smoothCore_to_donor hu
    obtain ⟨z, hz, he⟩ := donor_core_preimage q J D
    exact ⟨z, hz, (THW003.jetTransport J (SUPT.length q)).injective (he.trans hD)⟩

theorem nativeJet_closed_image (q : SUPT.Job) (J : ℕ) :
    nativeJet q J '' closure (Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
      (SUPT.torusCharts (SUPT.length q)) (uncoloured J)) =
      formDomain (energy q).geometry (radius (energy q)) J univ false := by
  rw [Fix2.MAG.image_closure_of_inverse_on _ (quotientJet q J) _
    (nativeJet q J).continuous (quotientJet q J).continuous
    (fun z _ => quotient_native q J z), nativeJet_smooth_image]
  rfl

end SFLean.Full.W.RESID409S
