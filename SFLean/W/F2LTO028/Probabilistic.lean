module

public import SFLean.W.F2LTO028.RouteCoding
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO028
open SFLean.SkeletonB

def environmentEquiv {K : ℕ} (S : SurgeryModel)
    (e : SFLean.Full.Routes.Cell K ≃ S.Cell) (henv : S.envMeas = ⊤) :
    Finset (SFLean.Full.Routes.Cell K) ≃ᵐ Finset S.Cell where
  toEquiv := Equiv.finsetCongr e
  measurable_toFun := measurable_of_countable _
  measurable_invFun := by rw [henv]; exact measurable_from_top

@[simp] theorem environmentEquiv_apply {K : ℕ} (S : SurgeryModel)
    (e : SFLean.Full.Routes.Cell K ≃ S.Cell) (henv : S.envMeas = ⊤)
    (B : Finset (SFLean.Full.Routes.Cell K)) : environmentEquiv S e henv B = B.image e := by
  exact Finset.map_eq_image _ _

@[simp] theorem environmentEquiv_symm_apply {K : ℕ} (S : SurgeryModel)
    (e : SFLean.Full.Routes.Cell K ≃ S.Cell) (henv : S.envMeas = ⊤)
    (B : Finset S.Cell) : (environmentEquiv S e henv).symm B = back e B := by
  exact Finset.map_eq_image _ _

theorem rare_back {K : ℕ} (S : SurgeryModel) (e : SFLean.Full.Routes.Cell K ≃ S.Cell)
    (henv : S.envMeas = ⊤) (β : Measure (Finset S.Cell)) (p : ℝ)
    (h : Prescribed S β p) : SFLean.Skeleton.RareEnvironment
      (β.map (environmentEquiv S e henv).symm) p := by
  intro F
  rw [(environmentEquiv S e henv).symm.map_apply]
  have hs : (environmentEquiv S e henv).symm ⁻¹' {B | F ⊆ B} =
      {B | F.image e ⊆ B} := by
    ext B
    change F ⊆ (environmentEquiv S e henv).symm B ↔ F.image e ⊆ B
    rw [environmentEquiv_symm_apply, Finset.image_subset_iff]
    exact forall_congr' fun x => by simp
  rw [hs]
  simpa only [Finset.card_image_of_injective _ e.injective] using h.2 (F.image e)

theorem allTorus_support (K : ℕ) [NeZero K]
    (b : Measure (Finset (SFLean.Full.Routes.Cell K))) :
    ∀ᵐ B ∂b, B ⊆ SFLean.Full.Routes.allTorus K := by
  apply Filter.Eventually.of_forall
  intro B x _
  exact Finset.mem_image.mpr ⟨x.coord, Finset.mem_univ _, by cases x; rfl⟩

theorem probabilistic_transfer {K : ℕ} [NeZero K] (S : SurgeryModel)
    (e : SFLean.Full.Routes.Cell K ≃ S.Cell)
    (f : SFLean.Full.Routes.WindingSeed K ≃ᵐ S.Skel)
    (henv : S.envMeas = ⊤)
    (hlaw : S.skelLaw = (SFLean.Full.Routes.windingLaw K).map f)
    (hd : ∀ x y, S.geom.dist (e x) (e y) = SFLean.Full.Routes.dist x y)
    (hr : ∀ B ω, raw e (S.router.route B (f ω)) =
      SFLean.Full.Routes.windingRouter K (back e B) ω)
    (hw : ∀ ω, S.router.skelCells (f ω) = (SFLean.Full.Routes.winding K ω).map e)
    (rc : SFLean.Skeleton.RouteConstants)
    (hR : S.cmp.R = rc.R) (hRc : S.cmp.Rc = rc.Rc)
    (hA : ∀ V ω ω', SFLean.Surgery.Astar S.router S.cmp.Rc V (f ω) (f ω') =
      SFLean.Full.Routes.overlap rc.Rc (back e V)
        (SFLean.Full.Routes.winding K ω) (SFLean.Full.Routes.winding K ω'))
    (h5 : SFLean.Skeleton.H5 (SFLean.Full.Routes.windingModel K)
      (SFLean.Full.Routes.allTorus K) K rc) :
    H5b S ⟨rc.K0,rc.κ,rc.p0,rc.Cacc,rc.Cch,rc.penv,rc.Cfin⟩ ∧
      H5d S ⟨rc.K0,rc.κ,rc.p0,rc.Cacc,rc.Cch,rc.penv,rc.Cfin⟩ K := by
  rcases h5 with ⟨hsk,hrouter,hprob,_,_,_,_,_,_,_,_,hb,_,hm⟩
  haveI : IsProbabilityMeasure (SFLean.Full.Routes.windingLaw K) := hprob
  let E := environmentEquiv S e henv
  have hbe (B : Finset (SFLean.Full.Routes.Cell K)) : back e (E B) = B :=
    (environmentEquiv_symm_apply S e henv (E B)).symm.trans (E.symm_apply_apply B)
  have hback (β : Measure (Finset S.Cell)) : (β.map E.symm).map E = β := by
    rw [Measure.map_map E.measurable E.symm.measurable]
    simp only [Function.comp_def, MeasurableEquiv.apply_symm_apply, Measure.map_id']
  constructor
  · intro β hβ p hp hpp hpres
    letI := hβ
    let b := β.map E.symm
    have hbprob : IsProbabilityMeasure b := inferInstance
    letI := hbprob
    have hprod : β.prod S.skelLaw =
        (b.prod (SFLean.Full.Routes.windingLaw K)).map (E.prodCongr f) := by
      conv_lhs => rw [← hback β, hlaw]
      exact Measure.map_prod_map _ _ E.measurable f.measurable
    have hnone (B : Finset S.Cell) (ω : SFLean.Full.Routes.WindingSeed K) :
        S.router.route B (f ω) = none ↔
          SFLean.Full.Routes.windingRouter K (back e B) ω = none := by
      rw [← hr, ← raw_injective e |>.eq_iff]
      rfl
    have hset : (E.prodCongr f) ⁻¹' {z | S.router.route z.1 z.2 = none} =
        {z : Finset (SFLean.Full.Routes.Cell K) × SFLean.Full.Routes.WindingSeed K |
          SFLean.Full.Routes.windingRouter K z.1 z.2 = none} := by
      ext z
      change S.router.route (E z.1) (f z.2) = none ↔ _
      rw [hnone]
      rw [hbe]
      rfl
    rw [hprod, (E.prodCongr f).map_apply, hset]
    have hs : MeasurableSet {z : Finset (SFLean.Full.Routes.Cell K) ×
        SFLean.Full.Routes.WindingSeed K |
        SFLean.Full.Routes.windingRouter K z.1 z.2 = none} :=
      hrouter.2.2 (show @MeasurableSet (Option (List (SFLean.Full.Routes.Cell K))) ⊤ {none}
        from trivial)
    rw [Measure.prod_apply hs]
    exact hb b p hbprob hp.1 hpp (allTorus_support K b) (rare_back S e henv β p hpres)
  · intro c hc p hp hpp ε hε β hβ hpres
    letI := hβ
    let b := β.map E.symm
    have hbprob : IsProbabilityMeasure b := inferInstance
    letI := hbprob
    have hprod : β.prod (S.skelLaw.prod S.skelLaw) =
        (b.prod ((SFLean.Full.Routes.windingLaw K).prod (SFLean.Full.Routes.windingLaw K))).map
          (E.prodCongr (f.prodCongr f)) := by
      conv_lhs => rw [← hback β, hlaw,
        Measure.map_prod_map _ _ f.measurable f.measurable]
      exact Measure.map_prod_map _ _ E.measurable (f.prodCongr f).measurable
    rw [hprod, lintegral_map_equiv]
    have hexp (z : Finset (SFLean.Full.Routes.Cell K) ×
        (SFLean.Full.Routes.WindingSeed K × SFLean.Full.Routes.WindingSeed K)) :
        ε * SFLean.Surgery.encounter S.geom S.cmp.R
          (S.router.skelCells (f z.2.1)) (S.router.skelCells (f z.2.2)) +
          c * SFLean.Surgery.Astar S.router S.cmp.Rc (E z.1) (f z.2.1) (f z.2.2) =
        ε * SFLean.Full.Routes.encounter rc.R
          (SFLean.Full.Routes.winding K z.2.1) (SFLean.Full.Routes.winding K z.2.2) +
          c * SFLean.Full.Routes.overlap rc.Rc z.1
            (SFLean.Full.Routes.winding K z.2.1) (SFLean.Full.Routes.winding K z.2.2) := by
      rw [hw, hw, encounter_map e (SFLean.Full.Routes.surgeryGeom K) S.geom hd,
        SFLean.Full.Routes.encounterDictionary, hR, hA]
      have hbk : back e (E z.1) = z.1 :=
        (environmentEquiv_symm_apply S e henv (E z.1)).symm.trans (E.symm_apply_apply z.1)
      rw [hbk]
    change (∫⁻ z, ENNReal.ofReal (Real.exp (ε * SFLean.Surgery.encounter S.geom S.cmp.R
      (S.router.skelCells (f z.2.1)) (S.router.skelCells (f z.2.2)) +
      c * SFLean.Surgery.Astar S.router S.cmp.Rc (E z.1) (f z.2.1) (f z.2.2)))
      ∂(b.prod ((SFLean.Full.Routes.windingLaw K).prod (SFLean.Full.Routes.windingLaw K)))) ≤ _
    simp_rw [hexp]
    have hj : Measurable (fun z : SFLean.Full.Routes.WindingSeed K ×
        SFLean.Full.Routes.WindingSeed K => (SFLean.Full.Routes.encounter rc.R
          (SFLean.Full.Routes.winding K z.1) (SFLean.Full.Routes.winding K z.2) : ℝ)) :=
      hsk.2.2.1
    have ho : Measurable (fun z : Finset (SFLean.Full.Routes.Cell K) ×
        (SFLean.Full.Routes.WindingSeed K × SFLean.Full.Routes.WindingSeed K) =>
        (SFLean.Full.Routes.overlap rc.Rc z.1
          (SFLean.Full.Routes.winding K z.2.1) (SFLean.Full.Routes.winding K z.2.2) : ℝ)) :=
      hsk.2.2.2.2
    have hf : Measurable (fun z : Finset (SFLean.Full.Routes.Cell K) ×
        (SFLean.Full.Routes.WindingSeed K × SFLean.Full.Routes.WindingSeed K) =>
        ENNReal.ofReal (Real.exp (ε * SFLean.Full.Routes.encounter rc.R
          (SFLean.Full.Routes.winding K z.2.1) (SFLean.Full.Routes.winding K z.2.2) +
          c * SFLean.Full.Routes.overlap rc.Rc z.1
            (SFLean.Full.Routes.winding K z.2.1) (SFLean.Full.Routes.winding K z.2.2)))) :=
      ENNReal.measurable_ofReal.comp
        ((((hj.comp measurable_snd).const_mul ε).add (ho.const_mul c)).exp)
    rw [lintegral_prod _ hf.aemeasurable]
    have ht := hm c p ε b hc hp.1 hpp hε.1 hε.2 hbprob
      (allTorus_support K b) (rare_back S e henv β p hpres)
    apply le_trans (le_of_eq (lintegral_congr (fun B => ?_))) ht
    exact lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable

end SFLean.Full.W.F2LTO028
