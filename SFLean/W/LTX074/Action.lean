module

public import SFLean.W.LTX074.Strata
public import SFLean.W.SGW020.ParametricMarginal
public import SFLean.W.SGW001.FiniteProduct
public import SFLean.W.SGW005.Normalize

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.LTX074

variable (S : SFLean.SkeletonB.SurgeryModel)

theorem measurable_tablePhi (h : S.MeasurableFamilyLaws)
    (ij : Finset ℕ × Finset ℕ) (T : Finset ij.1) :
    Measurable (fun z : LabelStratum S ij × (ij.1 → S.Path) =>
      (tableFiber S ij z.1.1).Φ T z.2) := by
  change Measurable (({z : LabelStratum S ij × (ij.1 → S.Path) |
    ∀ i ∈ T, ∀ k, k ≠ i → (z.2 i,z.2 k) ∈ S.codedCheck z.1.1 i k}).indicator
      (fun _ => (1 : ℝ≥0∞)))
  apply measurable_const.indicator
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      (h.2.2.2.2.2.2.1 i k).preimage
        ((measurable_subtype_coe.comp measurable_fst).prodMk
          (((measurable_pi_apply i).comp measurable_snd).prodMk
            ((measurable_pi_apply k).comp measurable_snd)))

theorem measurable_tableMarginal (h : S.MeasurableFamilyLaws)
    (hfinite : ∀ e i j, IsFiniteMeasure ((S.fiber e).K i j))
    (ij : Finset ℕ × Finset ℕ) (τ : ij.1 ≃ ij.2) (T : Finset ij.1)
    (f : LabelStratum S ij × (ij.1 → S.Path) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun z : LabelStratum S ij × (ij.1 → S.Path) =>
      lmarginal (fun i => (tableFiber S ij z.1.1).K i (τ i)) T
        (fun ω => f (z.1,ω)) z.2) := by
  let K : ij.1 → Kernel (LabelStratum S ij) S.Path := fun i =>
    S.codedKernel.comap (fun e => ((e.1,(i : ℕ)),(τ i : ℕ)))
      ((measurable_subtype_coe.prodMk measurable_const).prodMk measurable_const)
  apply SFLean.Full.W.SGW020.ParametricMarginalStatement_holds
    SFLean.Full.W.SGW001.FiniteProductStatement_holds
    SFLean.Full.W.SGW005.BoundedNormalizeStatement_holds K
  · intro i e
    change (tableFiber S ij e.1).K i (τ i) Set.univ ≠ ⊤
    rw [tableFiber_relabel S h ij e]
    letI := hfinite e.1 ((rowEquiv S h ij e).symm i)
      ((slotEquiv S h ij e).symm (τ i))
    change (S.fiber e.1).K ((rowEquiv S h ij e).symm i)
      ((slotEquiv S h ij e).symm (τ i)) Set.univ ≠ ⊤
    exact measure_ne_top _ _
  · exact hf

def tableAction (h : S.MeasurableFamilyLaws) (ij : Finset ℕ × Finset ℕ)
    (r : SFLean.Surgery.RowData ij.1 ij.2 S.Cell ℕ) (a : ℕ)
    (f : S.X → ℝ≥0∞)
    (z : S.Skel × (LabelStratum S ij × SFLean.Surgery.State ij.1 ij.2 S.Path)) : ℝ≥0∞ :=
  ∑ u : SFLean.Surgery.LabeledRoute S.geom r a,
    (tableFiber S ij z.2.1.1).qAct u.selected u.perm
      (fun τ => u.R S.router τ z.1)
      (fun τ ω => f (uncode S h ij (z.2.1,⟨τ,ω⟩))) z.2.2.matching z.2.2.paths

theorem measurable_tableAction (h : S.MeasurableFamilyLaws)
    [StandardBorelSpace S.X] [StandardBorelSpace S.Exp] [StandardBorelSpace S.Path]
    (hexp : Measurable S.exposed) (he : ∀ e y, S.exposed (S.embed e y) = e)
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (hfinite : ∀ e i j, IsFiniteMeasure ((S.fiber e).K i j))
    (hroute : ∀ B γ, MeasurableSet {Γ | S.router.route B Γ = γ})
    (ij : Finset ℕ × Finset ℕ) (r : SFLean.Surgery.RowData ij.1 ij.2 S.Cell ℕ)
    (a : ℕ) (f : S.X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (tableAction S h ij r a f) := by
  apply SFLean.Full.W.SGW021.measurable_of_countable_fibers
    (fun z : S.Skel × (LabelStratum S ij × SFLean.Surgery.State ij.1 ij.2 S.Path) =>
      z.2.2.matching)
  · intro σ
    exact (SFLean.Full.W.SGW021.measurableSet_matching σ).preimage
      (measurable_snd.comp measurable_snd)
  · intro σ
    have hmarg : ∀ u : SFLean.Surgery.LabeledRoute S.geom r a,
        Measurable (fun z : LabelStratum S ij × (ij.1 → S.Path) =>
          (tableFiber S ij z.1.1).qAct u.selected u.perm (fun _ => 1)
            (fun τ ω => f (uncode S h ij (z.1,⟨τ,ω⟩))) σ z.2) := by
      intro u
      have htest : Measurable (fun z : LabelStratum S ij × (ij.1 → S.Path) =>
          f (uncode S h ij (z.1,⟨SFLean.Surgery.ract σ u.perm,z.2⟩))) :=
        hf.comp ((measurable_uncode S h hexp he hd ij).comp
          (measurable_fst.prodMk (SFLean.Surgery.B14.measurable_mk _ measurable_snd)))
      have hn := measurable_tableMarginal S h hfinite ij
        (SFLean.Surgery.ract σ u.perm) u.selected _
        ((measurable_tablePhi S h ij u.selected).mul htest)
      have hz := measurable_tableMarginal S h hfinite ij
        (SFLean.Surgery.ract σ u.perm) u.selected _ (measurable_tablePhi S h ij u.selected)
      convert! hn.div hz using 1
      funext z
      simp [SFLean.Surgery.Fiber.qAct, SFLean.Surgery.Fiber.ZS]
    have hfixed : Measurable (fun z : S.Skel × (LabelStratum S ij ×
        SFLean.Surgery.State ij.1 ij.2 S.Path) =>
        ∑ u : SFLean.Surgery.LabeledRoute S.geom r a,
          (tableFiber S ij z.2.1.1).qAct u.selected u.perm
            (fun τ => u.R S.router τ z.1)
            (fun τ ω => f (uncode S h ij (z.2.1,⟨τ,ω⟩))) σ z.2.2.paths) := by
      apply Finset.measurable_sum
      intro u _
      have hr : Measurable (fun Γ => u.R S.router σ Γ) :=
        measurable_const.ite (hroute _ _) measurable_const
      have hcoords : Measurable (fun z : S.Skel × (LabelStratum S ij ×
          SFLean.Surgery.State ij.1 ij.2 S.Path) => (z.2.1,z.2.2.paths)) :=
        (measurable_fst.comp measurable_snd).prodMk
          (SFLean.Surgery.B14.measurable_paths.comp (measurable_snd.comp measurable_snd))
      convert! (hr.comp measurable_fst).mul ((hmarg u).comp hcoords) using 1
      funext z
      simp [SFLean.Surgery.Fiber.qAct]
    convert hfixed.comp measurable_subtype_coe using 1
    funext z
    dsimp [tableAction]
    rw [z.2]

def acceptedAct (B : Set S.Exp) (a : ℕ) (Γ : S.Skel) (x : S.X)
    (f : S.X → ℝ≥0∞) : ℝ≥0∞ :=
  if S.exposed x ∈ B then
    ∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows (S.exposed x)) a,
      (S.fiber (S.exposed x)).qAct u.selected u.perm (fun τ => u.R S.router τ Γ)
        (fun τ ω => f (S.embed (S.exposed x) ⟨τ,ω⟩)) (S.decode x).matching (S.decode x).paths
  else 0

theorem reading_embed
    (he : ∀ e y, S.exposed (S.embed e y) = e)
    (hi : ∀ e, Function.Injective (S.embed e))
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (e : S.Exp) (y : SFLean.Surgery.State (S.I e) (S.J e) S.Path) :
    (⟨S.exposed (S.embed e y),S.decode (S.embed e y)⟩ :
      Σ e, SFLean.Surgery.State (S.I e) (S.J e) S.Path) = ⟨e,y⟩ := by
  have hinj : Function.Injective
      (fun z : Σ e, SFLean.Surgery.State (S.I e) (S.J e) S.Path => S.embed z.1 z.2) := by
    rintro ⟨e,y⟩ ⟨e',z⟩ h
    have hee : e = e' := (he e y).symm.trans ((congrArg S.exposed h).trans (he e' z))
    subst e'
    exact congrArg (Sigma.mk e) (hi e h)
  apply hinj
  exact hd _

theorem acceptedAct_embed
    (he : ∀ e y, S.exposed (S.embed e y) = e)
    (hi : ∀ e, Function.Injective (S.embed e))
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (B : Set S.Exp) (a : ℕ) (Γ : S.Skel) (f : S.X → ℝ≥0∞)
    (e : S.Exp) (y : SFLean.Surgery.State (S.I e) (S.J e) S.Path) :
    acceptedAct S B a Γ (S.embed e y) f =
      if e ∈ B then
        ∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows e) a,
          (S.fiber e).qAct u.selected u.perm (fun τ => u.R S.router τ Γ)
            (fun τ ω => f (S.embed e ⟨τ,ω⟩)) y.matching y.paths
      else 0 :=
  congrArg (fun z : Σ e, SFLean.Surgery.State (S.I e) (S.J e) S.Path =>
    if z.1 ∈ B then
      ∑ u : SFLean.Surgery.LabeledRoute S.geom (S.rows z.1) a,
        (S.fiber z.1).qAct u.selected u.perm (fun τ => u.R S.router τ Γ)
          (fun τ ω => f (S.embed z.1 ⟨τ,ω⟩)) z.2.matching z.2.paths else 0)
    (reading_embed S he hi hd e y)

theorem acceptedAct_stratum (h : S.MeasurableFamilyLaws)
    (hr : ∀ e, (S.rows e).Λact = S.active ∧ (S.rows e).M = S.M ∧
      (S.rows e).mstar = S.mst)
    (he : ∀ e y, S.exposed (S.embed e y) = e)
    (hi : ∀ e, Function.Injective (S.embed e))
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (B : Set S.Exp)
    (hgood : ∀ e ∈ B, SFLean.Surgery.FiberLaws (S.fiber e))
    (a : ℕ) (Γ : S.Skel) (f : S.X → ℝ≥0∞) (hf : Measurable f)
    (hemb : ∀ e, Measurable (S.embed e))
    (ij : Finset ℕ × Finset ℕ) (e : LabelStratum S ij)
    (y : SFLean.Surgery.State ij.1 ij.2 S.Path) :
    acceptedAct S B a Γ (uncode S h ij (e,y)) f =
      if e.1 ∈ B then tableAction S h ij (tableRows S ij e.1) a f (Γ,(e,y)) else 0 := by
  change acceptedAct S B a Γ (S.embed _ _) f = _
  rw [acceptedAct_embed S he hi hd]
  split_ifs with hb
  · unfold tableAction
    rw [tableRows_relabel S h hr ij e, tableFiber_relabel S h ij e]
    have heq : relabelMatching (rowEquiv S h ij e) (slotEquiv S h ij e)
        (relabelState (rowEquiv S h ij e).symm (slotEquiv S h ij e).symm y).matching =
        y.matching := by
      ext i
      simp [relabelState, relabelMatching]
    have ht := relabel_action S.geom (S.rows e.1) (S.fiber e.1) (hgood _ hb)
      (rowEquiv S h ij e) (slotEquiv S h ij e) S.router a Γ
      (fun z => f (S.embed e.1 z)) (hf.comp (hemb _))
      (relabelState (rowEquiv S h ij e).symm (slotEquiv S h ij e).symm y).matching y.paths
    rw [heq] at ht
    exact ht.symm
  · rfl

end SFLean.Full.W.LTX074
