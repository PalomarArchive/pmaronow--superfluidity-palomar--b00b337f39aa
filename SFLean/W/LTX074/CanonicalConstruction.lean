module

public import SFLean.W.LTX074.MeasurableAction
public import SFLean.Full.Torus.SurgeryBridge

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.LTX074

theorem exists_accepted (S : SFLean.SkeletonB.SurgeryModel) (hmatching : S.MatchingLaws)
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (hroute : ∀ B γ, MeasurableSet {Γ | S.router.route B Γ = γ})
    (B : Set S.Exp) (hB : MeasurableSet B)
    (hgood : ∀ e ∈ B, SFLean.Surgery.GoodFiber S.geom (S.rows e) (S.fiber e) S.router S.cmp) :
    ∃ q : ℕ → Kernel (S.Skel × S.X) S.X,
      (SFLean.Full.Torus.installConstruction S
        (B,q,SFLean.Full.Surgery.averageKernel S.m S.skelLaw q)).ConstructionLaws := by
  have hmeas := measurable_acceptedAct S hmatching hd hroute B hB
    (fun e he => (hgood e he).1.2.2.1)
  rcases hmatching with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  have hemb : ∀ e, Measurable (S.embed e) := fun e => (hrows e).2.2.2.2.2.1
  have he : ∀ e y, S.exposed (S.embed e y) = e := fun e => (hrows e).2.2.2.2.2.2.1
  have hi : ∀ e, Function.Injective (S.embed e) := fun e => (hrows e).2.2.2.2.2.2.2.2
  have hex (a : ℕ) (z : S.Skel × S.X) :
      ∃ μ : Measure S.X, μ Set.univ ≤ 1 ∧
        (∀ f : S.X → ℝ≥0∞, Measurable f →
          (∫⁻ y, f y ∂μ) = acceptedAct S B a z.1 z.2 f) ∧
        (S.exposed z.2 ∉ B → μ = 0) := by
    by_cases hz : S.exposed z.2 ∈ B
    · obtain ⟨q,Q,hq,_,_,htest⟩ := SFLean.Surgery.B14.kernel_realization
        S.geom (S.rows (S.exposed z.2)) (S.fiber (S.exposed z.2)) S.router S.cmp
        (hgood _ hz) a z.1
      refine ⟨(q (S.decode z.2)).map (S.embed (S.exposed z.2)), ?_, ?_, ?_⟩
      · rw [Measure.map_apply (hemb _) MeasurableSet.univ, Set.preimage_univ]
        exact hq _
      · intro f hf
        rw [lintegral_map hf (hemb _)]
        simpa only [acceptedAct, ite_eq_left hz] using
          htest (fun y => f (S.embed (S.exposed z.2) y))
            (hf.comp (hemb _)) (S.decode z.2)
      · exact fun hn => (hn hz).elim
    · refine ⟨0,by simp,?_,fun _ => rfl⟩
      intro f hf
      simp [acceptedAct,hz]
  choose μ hμ using hex
  have hkernel (a : ℕ) : Measurable (μ a) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have ht := hmeas a (A.indicator (fun _ => 1)) (measurable_const.indicator hA)
    have heq : (fun z => μ a z A) =
        (fun z => acceptedAct S B a z.1 z.2 (A.indicator (fun _ => 1))) := by
      funext z
      simpa only [lintegral_indicator_const hA,one_mul] using
        (hμ a z).2.1 (A.indicator (fun _ => 1)) (measurable_const.indicator hA)
    rw [heq]
    exact ht
  let q : ℕ → Kernel (S.Skel × S.X) S.X := fun a => ⟨μ a,hkernel a⟩
  refine ⟨q,?_⟩
  dsimp only [SFLean.SkeletonB.SurgeryModel.ConstructionLaws,
    SFLean.Full.Torus.installConstruction]
  refine ⟨?_,?_,hd⟩
  · intro a ha
    refine ⟨fun z => (hμ a z).1,?_,?_⟩
    · intro x hx Γ
      exact (hμ a (Γ,x)).2.2 hx
    · intro e heB Γ f hf y
      change (∫⁻ z, f z ∂μ a (Γ,S.embed e y)) = _
      rw [(hμ a (Γ,S.embed e y)).2.1 f hf, acceptedAct_embed S he hi hd, if_pos heB]
  · intro x A
    change ((S.m : ℝ≥0∞)⁻¹ •
      ((∑ a ∈ Finset.Icc 1 S.m, SFLean.Variance.mixture S.skelLaw (q a)) x)) A = _
    rw [Measure.smul_apply,smul_eq_mul,Kernel.finsetSum_apply']
    rfl

theorem CanonicalConstructionBridgeStatement_holds :
    SFLean.Full.Torus.CanonicalConstructionBridgeStatement := by
  intro S hmatching hanalytic hd rc K h5
  rcases h5 with ⟨hG,hC,henv,hprob,hκ,hp,hpenv,hR,hRc,hroute,hlist,
    hbad,hvuln,h5a,h5c,h5d⟩
  obtain ⟨B,hB,hνB,hgood⟩ :=
    SFLean.Full.Surgery.goodFiberSelection S hmatching hanalytic h5a
  obtain ⟨q,hq⟩ := exists_accepted S hmatching hd hroute B hB hgood
  have hex : ∃ d : SFLean.Full.Torus.ConstructionData S,
      SFLean.SkeletonB.GoodSetLaws (SFLean.Full.Torus.installConstruction S d) ∧
      (SFLean.Full.Torus.installConstruction S d).ConstructionLaws :=
    ⟨(B,q,SFLean.Full.Surgery.averageKernel S.m S.skelLaw q),⟨hB,hνB,hgood⟩,hq⟩
  exact Classical.epsilon_spec hex

end SFLean.Full.W.LTX074
