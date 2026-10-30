module

public import SFLean.W.RESID310.L2
public import SFLean.W.WSFK01.SmoothCore

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID310
open SFLean.Full.Defs.Paths
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.CMM08

variable (a : Contrib.CMM.Application) (ha : a.Valid)
  (U : Set R3) (hgeo : a.q.geometry = .container U)
  (σ : Assignment a.q.N (a.nstar + 1))

theorem map_smoothJet (z : SectorJet (d := 3) a.geometry σ)
    (hz : z ∈ sectorSmoothCore a.geometry (pathCharts a) σ) :
    Fix2.MAG.mapJet (extendL2 a ha U hgeo σ) z ∈
      Contrib.BHYP.euclideanSmoothJets (Direction a.q.N) (flatAllowed a σ) := by
  obtain ⟨f, hfs, hfc, hs, hf, hg, rfl⟩ := hz
  have hfs' := (native_smooth a U hgeo f).mp hfs
  let F := f ∘ unflatten a.q.N
  have hf0 (x : Start a.q.N) (hx : x ∉ colorAllowed a.geometry σ) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  have hd0 (p : Direction a.q.N) (x : Start a.q.N)
      (hx : x ∉ colorAllowed a.geometry σ) :
      liftedDerivative (pathCharts a) f p x = 0 :=
    derivative_zero_outside a U hgeo f p x (fun h => hx (hs h))
  have hF : MemLp F 2 (Contrib.BHYP.euclideanLaw (Direction a.q.N)) := by
    apply WSFK01.memLp_of_restrict_zero _ _ (flatAllowed_open a ha σ).measurableSet
    · exact hf.comp_measurePreserving (unflatten_restrict_preserving a ha U hgeo σ)
    · exact fun x hx => hf0 _ hx
  have hd (p : Direction a.q.N) :
      Contrib.BHYP.euclideanDerivative (Direction a.q.N) F p =
        fun x => liftedDerivative (pathCharts a) f p (unflatten a.q.N x) := by
    funext x
    simpa only [flatten, ContinuousLinearEquiv.symm_apply_apply] using
      derivative_flatten a U hgeo f hfs' p (unflatten a.q.N x)
  have hgrad (p : Direction a.q.N) :
      MemLp (Contrib.BHYP.euclideanDerivative (Direction a.q.N) F p) 2
        (Contrib.BHYP.euclideanLaw (Direction a.q.N)) := by
    rw [hd]
    apply WSFK01.memLp_of_restrict_zero _ _ (flatAllowed_open a ha σ).measurableSet
    · exact (hg p).comp_measurePreserving (unflatten_restrict_preserving a ha U hgeo σ)
    · exact fun x hx => hd0 p _ hx
  refine ⟨F, hfs'.comp (unflatten a.q.N).contDiff,
    hfc.comp_homeomorph (unflatten a.q.N).toHomeomorph, ?_, hF, hgrad, ?_⟩
  · change tsupport (f ∘ (unflatten a.q.N).toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage]
    exact preimage_mono hs
  · apply PiLp.ext
    intro p
    cases p with
    | none => exact extend_toLp_congr a ha U hgeo σ f F hf hF hf0 (by intro x; rfl)
    | some p =>
      exact extend_toLp_congr a ha U hgeo σ (liftedDerivative (pathCharts a) f p)
        (Contrib.BHYP.euclideanDerivative (Direction a.q.N) F p) (hg p) (hgrad p) (hd0 p)
        (derivative_flatten a U hgeo f hfs' p)

theorem smoothJet_preimage
    (u : Operators.FormJet (Contrib.BHYP.EuclideanL2 (Direction a.q.N)) (Direction a.q.N))
    (hu : u ∈ Contrib.BHYP.euclideanSmoothJets (Direction a.q.N) (flatAllowed a σ)) :
    ∃ z ∈ sectorSmoothCore a.geometry (pathCharts a) σ,
      Fix2.MAG.mapJet (extendL2 a ha U hgeo σ) z = u := by
  obtain ⟨f, hfs, hfc, hs, hf, hg, rfl⟩ := hu
  let F := f ∘ flatten a.q.N
  have hFs : ContDiff ℝ ∞ F := hfs.comp (flatten a.q.N).contDiff
  have hback : (F ∘ unflatten a.q.N) = f := by
    funext x
    exact congrArg f ((unflatten a.q.N).symm_apply_apply x)
  have hsupport : tsupport F ⊆ colorAllowed a.geometry σ := by
    change tsupport (f ∘ (flatten a.q.N).toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro x hx
    have h := hs hx
    change unflatten a.q.N (flatten a.q.N x) ∈ colorAllowed a.geometry σ at h
    simpa only [flatAllowed, mem_preimage, flatten,
      ContinuousLinearEquiv.apply_symm_apply] using h
  have hF : MemLp F 2 (sectorLaw a σ) :=
    (hf.restrict (flatAllowed a σ)).comp_measurePreserving
      (flatten_restrict_preserving a ha U hgeo σ)
  have hd (p : Direction a.q.N) (x : Start a.q.N) :
      Contrib.BHYP.euclideanDerivative (Direction a.q.N) f p (flatten a.q.N x) =
        liftedDerivative (pathCharts a) F p x := by
    have h := derivative_flatten a U hgeo F hFs p x
    rwa [hback] at h
  have hgrad (p : Direction a.q.N) :
      MemLp (liftedDerivative (pathCharts a) F p) 2 (sectorLaw a σ) := by
    have h := ((hg p).restrict (flatAllowed a σ)).comp_measurePreserving
      (flatten_restrict_preserving a ha U hgeo σ)
    exact (memLp_congr_ae (Eventually.of_forall (hd p))).mp h
  refine ⟨Operators.makeJet (hF.toLp F)
    (fun p => (hgrad p).toLp (liftedDerivative (pathCharts a) F p)), ?_, ?_⟩
  · refine ⟨F, (native_smooth a U hgeo F).mpr hFs,
      hfc.comp_homeomorph (flatten a.q.N).toHomeomorph, hsupport, hF, hgrad, ?_⟩
    apply PiLp.ext
    intro p
    cases p <;> rfl
  · apply PiLp.ext
    intro p
    cases p with
    | none =>
      exact extend_toLp_congr a ha U hgeo σ F f hF hf
        (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsupport h)))
        (fun _ => rfl)
    | some p =>
      exact extend_toLp_congr a ha U hgeo σ (liftedDerivative (pathCharts a) F p)
        (Contrib.BHYP.euclideanDerivative (Direction a.q.N) f p) (hgrad p) (hg p)
        (fun x hx => derivative_zero_outside a U hgeo F p x
          (fun h => hx (hsupport h))) (hd p)

theorem smoothJet_image :
    Fix2.MAG.mapJet (extendL2 a ha U hgeo σ) '' sectorSmoothCore a.geometry (pathCharts a) σ =
      Contrib.BHYP.euclideanSmoothJets (Direction a.q.N) (flatAllowed a σ) := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact map_smoothJet a ha U hgeo σ z hz
  · exact fun u hu => smoothJet_preimage a ha U hgeo σ u hu

theorem closedJet_image :
    Fix2.MAG.mapJet (extendL2 a ha U hgeo σ) '' sectorDomain a σ =
      Contrib.BHYP.euclideanFormDomain (Direction a.q.N) (flatAllowed a σ) := by
  have hinv : ∀ z ∈ sectorSmoothCore a.geometry (pathCharts a) σ,
      Fix2.MAG.mapJet (restrictL2 a ha U hgeo σ)
        (Fix2.MAG.mapJet (extendL2 a ha U hgeo σ) z) = z := by
    intro z _
    apply PiLp.ext
    intro p
    cases p <;> exact restrict_extendL2 a ha U hgeo σ _
  change _ '' closure _ = closure _
  rw [Fix2.MAG.image_closure_of_inverse_on _ _ _ (Fix2.MAG.continuous_mapJet _)
    (Fix2.MAG.continuous_mapJet _) hinv, smoothJet_image]

end SFLean.Full.W.RESID310
