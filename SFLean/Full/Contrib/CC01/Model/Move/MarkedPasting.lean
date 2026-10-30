module

public import SFLean.Full.Contrib.CC01.Model.Move.MarkedAction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Surgery
open SFLean.Full.W.LTX074

variable (S : SFLean.SkeletonB.SurgeryModel)

attribute [local irreducible] markedSum

theorem markedAct_embed
    (he : ∀ E y, S.exposed (S.embed E y) = E)
    (hi : ∀ E, Function.Injective (S.embed E))
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (E : S.Exp) (y : State (S.I E) (S.J E) S.Path) (a : ℕ) (Γ : S.Skel)
    (f : Marks S → S.X × S.X → ℝ≥0∞) :
    markedAct S a Γ (S.embed E y) f = markedSum S E a Γ (S.embed E y) y f := by
  change markedSum S (S.exposed (S.embed E y)) a Γ (S.embed E y) (S.decode (S.embed E y)) f = _
  have hh := reading_embed S he hi hd E y
  exact congrArg (fun z : Σ E, State (S.I E) (S.J E) S.Path =>
    markedSum S z.1 a Γ (S.embed E y) z.2 f) hh

theorem markedSum_stratum (h : S.MeasurableFamilyLaws)
    (hr : ∀ E, (S.rows E).Λact = S.active ∧ (S.rows E).M = S.M ∧
      (S.rows E).mstar = S.mst)
    (hF : ∀ E, FiberLaws (S.fiber E))
    (hemb : ∀ E, Measurable (S.embed E))
    (ij : Finset ℕ × Finset ℕ) (E : LabelStratum S ij)
    (y : State ij.1 ij.2 S.Path) (a : ℕ) (Γ : S.Skel)
    (f : Marks S → S.X × S.X → ℝ≥0∞) (hf : ∀ c, Measurable (f c)) :
    markedSum S E.1 a Γ (uncode S h ij (E,y))
      (relabelState (rowEquiv S h ij E).symm (slotEquiv S h ij E).symm y) f =
      tableMarkedAct S h ij (tableRows S ij E.1) a f (Γ,(E,y)) := by
  unfold markedSum
  let r := rowEquiv S h ij E
  let s := slotEquiv S h ij E
  let x := uncode S h ij (E,y)
  let old := relabelState r.symm s.symm y
  have hσ : relabelMatching r s old.matching = y.matching := by
    ext i
    simp [old, relabelState, relabelMatching]
  symm
  dsimp only [tableMarkedAct]
  rw [tableRows_relabel S h hr ij E, tableFiber_relabel S h ij E]
  rw [← (relabelLabeledRoute S.geom (S.rows E.1) r s a).sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  have hmark :
      ((relabelLabeledRoute S.geom (S.rows E.1) r s a u).1.toRoute.cells,
        (relabelLabeledRoute S.geom (S.rows E.1) r s a u).2.rows.map Subtype.val) =
      routeMark S E.1 u := by
    change (_,_) = (u.1.toRoute.cells,u.2.rows.map (S.rowCode E.1))
    apply Prod.ext
    · rfl
    · change (relabelLabeling (S.rows E.1) r s u.1.toRoute a u.2).rows.map Subtype.val = _
      rw [relabel_labeling_rows, List.map_map]
      congr 1
  rw [hmark]
  have htest : Measurable (fun z : State (S.I E.1) (S.J E.1) S.Path =>
      f (routeMark S E.1 u) (x,S.embed E.1 z)) :=
    (hf _).comp (measurable_const.prodMk (hemb _))
  have ht := relabel_qAct (S.fiber E.1) (hF E.1) r s u.selected u.perm
    (relabelLabeledRoute S.geom (S.rows E.1) r s a u).perm
    (relabel_labeling_perm (S.rows E.1) r s u.2)
    (fun τ => (relabelLabeledRoute S.geom (S.rows E.1) r s a u).R S.router τ Γ)
    (fun z => f (routeMark S E.1 u) (x,S.embed E.1 z)) htest old.matching y.paths
  rw [hσ] at ht
  simp_rw [relabel_route_rate] at ht
  change (relabelFiber (S.fiber E.1) r s).qAct
    (relabelLabeling (S.rows E.1) r s u.1.toRoute a u.2).selected _ _ _ _ _ = _
  rw [relabel_labeling_selected]
  exact ht

theorem measurable_markedAct (hmatching : S.MatchingLaws)
    (hF : ∀ E, FiberLaws (S.fiber E))
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (hroute : ∀ B γ, MeasurableSet {Γ | S.router.route B Γ = γ})
    (f : Marks S → S.X × S.X → ℝ≥0∞) (hf : ∀ c, Measurable (f c)) (a : ℕ) :
    Measurable (fun z : S.Skel × S.X => markedAct S a z.1 z.2 f) := by
  rcases hmatching with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  letI := hC
  letI := hE
  letI := hX
  letI := hP
  have hr : ∀ E, (S.rows E).Λact = S.active ∧ (S.rows E).M = S.M ∧
      (S.rows E).mstar = S.mst := fun E => ⟨(hrows E).1,(hrows E).2.1,(hrows E).2.2.1⟩
  have hemb : ∀ E, Measurable (S.embed E) := fun E => (hrows E).2.2.2.2.2.1
  have he : ∀ E y, S.exposed (S.embed E y) = E := fun E => (hrows E).2.2.2.2.2.2.1
  have hi : ∀ E, Function.Injective (S.embed E) := fun E => (hrows E).2.2.2.2.2.2.2.2
  have hfinite : ∀ E i j, IsFiniteMeasure ((S.fiber E).K i j) := fun E => (hlaws E).2.1
  apply measurable_on_labelStrata S hMF hexp hd
  intro ij
  have ht := SFLean.Full.W.SGW021.measurable_countable_selection
    (X := S.Skel × (LabelStratum S ij × State ij.1 ij.2 S.Path))
    (Y := ℝ≥0∞) (T := RowTables ij S.Cell)
    (fun z => rowTables S ij z.2.1.1)
    (fun t => (measurableSet_rowTables S hMF ij t).preimage
      (measurable_subtype_coe.comp measurable_snd.fst))
    (fun t => tableMarkedAct S hMF ij (rowsFromTables S ij t) a f)
    (fun t => measurable_tableMarkedAct S hMF hexp he hd hfinite hroute
      ij (rowsFromTables S ij t) a f hf)
  convert ht using 1
  funext z
  change markedAct S a z.1 (S.embed _ _) f = _
  rw [markedAct_embed S he hi hd]
  exact markedSum_stratum S hMF hr hF hemb ij z.2.1 z.2.2 a z.1 f hf

end SFLean.Full.Contrib.CC01.Model.Move
