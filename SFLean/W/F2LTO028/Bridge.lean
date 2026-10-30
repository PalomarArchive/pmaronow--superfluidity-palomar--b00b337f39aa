module

public import SFLean.W.F2LTO028.Stability
public import SFLean.W.F2LTO028.Probabilistic
public import SFLean.W.F2LTO028.Measurable

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO028
open SFLean.SkeletonB SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem route_measurability {K : ℕ} (S : SurgeryModel)
    (e : SFLean.Full.Routes.Cell K ≃ S.Cell)
    (f : SFLean.Full.Routes.WindingSeed K ≃ᵐ S.Skel)
    (hr : ∀ B ω, raw e (S.router.route B (f ω)) =
      SFLean.Full.Routes.windingRouter K (back e B) ω)
    (hw : ∀ ω, S.router.skelCells (f ω) = (SFLean.Full.Routes.winding K ω).map e)
    (R Rc : ℕ)
    (hsk : SFLean.Skeleton.SkeletonMeasurable (SFLean.Full.Routes.windingModel K) R Rc)
    (hm : SFLean.Skeleton.RouterMeasurable (SFLean.Full.Routes.windingModel K)) :
    (∀ B γ, MeasurableSet {Γ | S.router.route B Γ = γ}) ∧
      (∀ l, MeasurableSet {Γ | S.router.skelCells Γ = l}) := by
  constructor
  · intro B γ
    have hh : @Measurable _ (Option (List (SFLean.Full.Routes.Cell K))) _ ⊤
        (fun Γ : S.Skel => SFLean.Full.Routes.windingRouter K (back e B) (f.symm Γ)) :=
      (hm.1 (back e B)).comp f.symm.measurable
    have hs := hh (show @MeasurableSet (Option (List (SFLean.Full.Routes.Cell K))) ⊤
      {raw e γ} from trivial)
    convert hs using 1
    ext Γ
    change S.router.route B Γ = γ ↔
      SFLean.Full.Routes.windingRouter K (back e B) (f.symm Γ) = raw e γ
    rw [← hr, f.apply_symm_apply, (raw_injective e).eq_iff]
  · intro l
    have hs : MeasurableSet {ω : SFLean.Full.Routes.WindingSeed K |
        (SFLean.Full.Routes.winding K ω).map e = l} :=
      hsk.2.1 (show @MeasurableSet (List (SFLean.Full.Routes.Cell K)) ⊤
        {L | L.map e = l} from trivial)
    convert hs.preimage f.symm.measurable using 1
    ext Γ
    change S.router.skelCells Γ = l ↔ (SFLean.Full.Routes.winding K (f.symm Γ)).map e = l
    rw [← hw, f.apply_symm_apply]

theorem avoidance_transfer {K : ℕ} [NeZero K] (S : SurgeryModel)
    (e : SFLean.Full.Routes.Cell K ≃ S.Cell)
    (f : SFLean.Full.Routes.WindingSeed K ≃ S.Skel)
    (hr : ∀ B ω, raw e (S.router.route B (f ω)) =
      SFLean.Full.Routes.windingRouter K (back e B) ω)
    (ha : ∀ E, (S.rows E).Λact = S.active) (hfull : ∀ v, v ∈ S.active)
    (hav : ∀ B : Set (SFLean.Full.Routes.Cell K),
      B ⊆ (SFLean.Full.Routes.allTorus K : Set (SFLean.Full.Routes.Cell K)) →
      ∀ ω P, SFLean.Full.Routes.windingRouter K B ω = some P →
        (P.toFinset : Set (SFLean.Full.Routes.Cell K)) ⊆
          (SFLean.Full.Routes.allTorus K : Set (SFLean.Full.Routes.Cell K)) \ B) :
    ∀ E, SFLean.Surgery.H5a (S.rows E) S.router := by
  intro E B _ Γ γ hγ v hv
  obtain ⟨ω,rfl⟩ := f.surjective Γ
  have hc := hr B ω
  rw [hγ] at hc
  change some (γ.cells.map e.symm) = SFLean.Full.Routes.windingRouter K (back e B) ω at hc
  have hs : (back e B : Set (SFLean.Full.Routes.Cell K)) ⊆
      (SFLean.Full.Routes.allTorus K : Set (SFLean.Full.Routes.Cell K)) := by
    intro x _
    exact Finset.mem_image.mpr ⟨x.coord,Finset.mem_univ _,by cases x; rfl⟩
  have hh := hav (back e B) hs ω _ hc.symm
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩))
  refine ⟨by rw [ha]; exact hfull v, ?_⟩
  simpa only [Finset.mem_coe, mem_back, Equiv.apply_symm_apply] using hh.2

theorem RouteModelBridgeStatementV2_holds : SFLean.Full.Fix2.LTOR.RouteModelBridgeStatementV2 := by
  intro _ c hc p hp A henc
  change H5 A.seed (surgeryRC c.toRouteChoice) p.K.val
  have hK : 20 ≤ p.K.val := by
    have h₁ := hc.1.2.2.2.1
    have h₂ := hp.2.2.2.1
    omega
  letI : NeZero p.K.val := ⟨p.K.property.ne'⟩
  have hsource := hc.2.2 p.K.val hK
  have hdist : ∀ x y, A.seed.geom.dist (A.routeCellEquiv x) (A.routeCellEquiv y) =
      SFLean.Full.Routes.dist x y := encoding_dist c p A henc
  have hraw : ∀ B ω, raw A.routeCellEquiv (A.seed.router.route B (A.skelEquiv ω)) =
      SFLean.Full.Routes.windingRouter p.K.val (back A.routeCellEquiv B) ω :=
    encoding_raw c p A henc
  have henv : A.seed.envMeas = ⊤ := encoding_environment_v2 c p A henc
  have henc' := henc
  rcases henc' with ⟨_,_,_,_,_,_,hfm,hfi,hMF,hstr,hdecode,_,_,_,_,_,_,_,hactive,
    hrows,_,_,hlaw,hw,_,hRint,_,hR,hRc,_⟩
  have hfamily : A.seed.MeasurableFamilyLaws := hMF
  have hexposed : Measurable A.seed.exposed := hstr.2.2.2.2.2.1
  have hdecode' : ∀ x, A.seed.embed (A.seed.exposed x) (A.seed.decode x) = x := hdecode
  have hrows' : ∀ E, (A.seed.rows E).Λact = A.seed.active := fun E => (hrows E).1
  have hmst : ∀ E, (A.seed.rows E).mstar = A.seed.mst := by
    intro E
    exact (hrows E).2.2.trans (by
      rcases henc with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hh,_⟩
      exact hh.symm)
  letI : Countable A.seed.Cell := hstr.2.1
  let f : SFLean.Full.Routes.WindingSeed p.K.val ≃ᵐ A.seed.Skel :=
    ⟨A.skelEquiv,hfm,hfi⟩
  have hwalk : ∀ ω, A.seed.router.skelCells (f ω) =
      (SFLean.Full.Routes.winding p.K.val ω).map A.routeCellEquiv := hw
  have hradius : A.seed.cmp.R = c.rc.R := hR
  have hrange : A.seed.cmp.Rc = c.rc.Rc := hRc
  have hrint : A.seed.cmp.Rint = 123 := hRint
  have hsource' := hsource
  obtain ⟨hsk,hrmeas,hprob,hRbound,hRcbound,hκ,hp₀,_,_,hpenv,havoid,_,hstab,_⟩ := hsource'
  have hRcpos : 1 ≤ A.seed.cmp.Rc := by rw [hrange]; omega
  have hAst : ∀ V ω ω', SFLean.Surgery.Astar A.seed.router A.seed.cmp.Rc V (f ω) (f ω') =
      SFLean.Full.Routes.overlap c.rc.Rc (back A.routeCellEquiv V)
        (SFLean.Full.Routes.winding p.K.val ω) (SFLean.Full.Routes.winding p.K.val ω') := by
    intro V ω ω'
    have hh := encoding_Astar c p A henc A.seed.cmp.Rc V (by omega) hRcpos ω ω'
    exact hh.trans (by rw [hrange])
  have hAst' : ∀ V ω ω', SFLean.Surgery.Astar A.seed.router A.seed.cmp.Rc V (A.skelEquiv ω)
      (A.skelEquiv ω') = SFLean.Full.Routes.overlap A.seed.cmp.Rc (back A.routeCellEquiv V)
        (SFLean.Full.Routes.winding p.K.val ω) (SFLean.Full.Routes.winding p.K.val ω') := by
    intro V ω ω'
    exact encoding_Astar c p A henc A.seed.cmp.Rc V (by omega) hRcpos ω ω'
  have hroute := route_measurability A.seed A.routeCellEquiv f hraw hwalk _ _ hsk hrmeas
  have hbad := bad_vulnerable_measurable A.seed henv hfamily hexposed hdecode' hrows' hmst
  have hfull : ∀ v, v ∈ A.seed.active := by
    intro v
    obtain ⟨w,rfl⟩ := A.cellEquiv.surjective v
    rw [show A.seed.active = Finset.univ.image A.cellEquiv from hactive]
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  have hav := avoidance_transfer A.seed A.routeCellEquiv A.skelEquiv hraw hrows' hfull
    (fun B hB => (havoid B hB).2)
  have hst : SFLean.Full.Routes.RawStability (SFLean.Full.Routes.winding p.K.val)
      (SFLean.Full.Routes.windingRouter p.K.val) A.seed.cmp.R A.seed.cmp.Rc c.rc.Cch := by
    rw [hradius,hrange]
    exact hstab
  have hbc := probabilistic_transfer A.seed A.routeCellEquiv f henv hlaw hdist hraw hwalk
    c.rc hradius hrange hAst hsource
  haveI : StandardBorelSpace (SFLean.Full.Routes.WindingSeed p.K.val) := hsk.1
  haveI : IsProbabilityMeasure (SFLean.Full.Routes.windingLaw p.K.val) := hprob
  refine ⟨standardBorel_of_equiv A.skelEquiv hfm hfi, inferInstance, henv, ?_,
    hκ,hp₀,(fun c' hc' => (hpenv c' hc').1),?_,?_,hroute.1,hroute.2,
    (fun a => (hbad a).1),(fun a => (hbad a).2),hav,?_,?_⟩
  · rw [show A.seed.skelLaw = (SFLean.Full.Routes.windingLaw p.K.val).map f from hlaw]
    infer_instance
  · rw [hrint,hradius]
    simpa using hRbound
  · rw [hradius,hrange]
    exact hRcbound
  · intro Γ Γ' V B _ hB
    obtain ⟨ω,rfl⟩ := A.skelEquiv.surjective Γ
    obtain ⟨ω',rfl⟩ := A.skelEquiv.surjective Γ'
    exact h5c_transfer A.seed A.routeCellEquiv A.skelEquiv hdist hraw hwalk hAst'
      c.rc.Cch hst ω ω' V B hB
  · intro _ _
    exact hbc

end SFLean.Full.W.F2LTO028
