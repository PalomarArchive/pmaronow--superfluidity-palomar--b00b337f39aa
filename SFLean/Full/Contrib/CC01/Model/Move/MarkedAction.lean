module

public import SFLean.W.LTX074.MeasurableAction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Surgery
open SFLean.Full.W.LTX074

variable (S : SFLean.SkeletonB.SurgeryModel)

abbrev Marks := List S.Cell × List ℕ

def routeMark (E : S.Exp) {a : ℕ} (u : LabeledRoute S.geom (S.rows E) a) : Marks S :=
  (u.1.toRoute.cells, u.2.rows.map (S.rowCode E))

def markedSum (E : S.Exp) (a : ℕ) (Γ : S.Skel) (x : S.X)
    (y : State (S.I E) (S.J E) S.Path) (f : Marks S → S.X × S.X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ u : LabeledRoute S.geom (S.rows E) a,
    (S.fiber E).qAct u.selected u.perm (fun τ => u.R S.router τ Γ)
      (fun τ ω => f (routeMark S E u) (x,S.embed E ⟨τ,ω⟩)) y.matching y.paths

def markedAct (a : ℕ) (Γ : S.Skel) (x : S.X)
    (f : Marks S → S.X × S.X → ℝ≥0∞) : ℝ≥0∞ :=
  markedSum S (S.exposed x) a Γ x (S.decode x) f

def tableMarkedAct (h : S.MeasurableFamilyLaws) (ij : Finset ℕ × Finset ℕ)
    (r : RowData ij.1 ij.2 S.Cell ℕ) (a : ℕ)
    (f : Marks S → S.X × S.X → ℝ≥0∞)
    (z : S.Skel × (LabelStratum S ij × State ij.1 ij.2 S.Path)) : ℝ≥0∞ :=
  ∑ u : LabeledRoute S.geom r a,
    (tableFiber S ij z.2.1.1).qAct u.selected u.perm
      (fun τ => u.R S.router τ z.1)
      (fun τ ω => f (u.1.toRoute.cells,u.2.rows.map Subtype.val)
        (uncode S h ij z.2,uncode S h ij (z.2.1,⟨τ,ω⟩)))
      z.2.2.matching z.2.2.paths

theorem measurable_tableMarginal_param {A : Type} [MeasurableSpace A]
    (h : S.MeasurableFamilyLaws)
    (hfinite : ∀ E i j, IsFiniteMeasure ((S.fiber E).K i j))
    (ij : Finset ℕ × Finset ℕ) (e : A → LabelStratum S ij) (he : Measurable e)
    (τ : ij.1 ≃ ij.2) (U : Finset ij.1)
    (f : A × (ij.1 → S.Path) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun z : A × (ij.1 → S.Path) =>
      lmarginal (fun i => (tableFiber S ij (e z.1).1).K i (τ i)) U
        (fun ω => f (z.1,ω)) z.2) := by
  let K : ij.1 → Kernel A S.Path := fun i =>
    S.codedKernel.comap (fun a => (((e a).1,(i : ℕ)),(τ i : ℕ)))
      (((measurable_subtype_coe.comp he).prodMk measurable_const).prodMk measurable_const)
  apply SFLean.Full.W.SGW020.ParametricMarginalStatement_holds
    SFLean.Full.W.SGW001.FiniteProductStatement_holds
    SFLean.Full.W.SGW005.BoundedNormalizeStatement_holds K
  · intro i a
    change (tableFiber S ij (e a).1).K i (τ i) univ ≠ ⊤
    rw [tableFiber_relabel S h ij (e a)]
    letI := hfinite (e a).1 ((rowEquiv S h ij (e a)).symm i)
      ((slotEquiv S h ij (e a)).symm (τ i))
    change (S.fiber (e a).1).K ((rowEquiv S h ij (e a)).symm i)
      ((slotEquiv S h ij (e a)).symm (τ i)) univ ≠ ⊤
    exact measure_ne_top _ _
  · exact hf

theorem measurable_tableMarkedAct (h : S.MeasurableFamilyLaws)
    [StandardBorelSpace S.X] [StandardBorelSpace S.Exp] [StandardBorelSpace S.Path]
    (hexp : Measurable S.exposed) (he : ∀ E y, S.exposed (S.embed E y) = E)
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (hfinite : ∀ E i j, IsFiniteMeasure ((S.fiber E).K i j))
    (hroute : ∀ B γ, MeasurableSet {Γ | S.router.route B Γ = γ})
    (ij : Finset ℕ × Finset ℕ) (r : RowData ij.1 ij.2 S.Cell ℕ) (a : ℕ)
    (f : Marks S → S.X × S.X → ℝ≥0∞) (hf : ∀ c, Measurable (f c)) :
    Measurable (tableMarkedAct S h ij r a f) := by
  let A := LabelStratum S ij × State ij.1 ij.2 S.Path
  have hu : Measurable (uncode S h ij) := measurable_uncode S h hexp he hd ij
  apply SFLean.Full.W.SGW021.measurable_of_countable_fibers
    (fun z : S.Skel × A => z.2.2.matching)
  · intro σ
    exact (SFLean.Full.W.SGW021.measurableSet_matching σ).preimage measurable_snd.snd
  · intro σ
    have hmarg (u : LabeledRoute S.geom r a) :
        Measurable (fun z : A × (ij.1 → S.Path) =>
          (tableFiber S ij z.1.1.1).qAct u.selected u.perm (fun _ => 1)
            (fun τ ω => f (u.1.toRoute.cells,u.2.rows.map Subtype.val)
              (uncode S h ij z.1,uncode S h ij (z.1.1,⟨τ,ω⟩))) σ z.2) := by
      let τ := ract σ u.perm
      have hφ : Measurable (fun z : A × (ij.1 → S.Path) =>
          (tableFiber S ij z.1.1.1).Φ u.selected z.2) :=
        (measurable_tablePhi S h ij u.selected).comp
          (measurable_fst.fst.prodMk measurable_snd)
      have ht : Measurable (fun z : A × (ij.1 → S.Path) =>
          f (u.1.toRoute.cells,u.2.rows.map Subtype.val)
            (uncode S h ij z.1,uncode S h ij (z.1.1,⟨τ,z.2⟩))) :=
        (hf _).comp ((hu.comp measurable_fst).prodMk
          (hu.comp (measurable_fst.fst.prodMk (B14.measurable_mk τ measurable_snd))))
      have hn := measurable_tableMarginal_param S h hfinite ij
        (Prod.fst : A → LabelStratum S ij) measurable_fst τ u.selected _ (hφ.mul ht)
      have hz := measurable_tableMarginal_param S h hfinite ij
        (Prod.fst : A → LabelStratum S ij) measurable_fst τ u.selected _ hφ
      convert hn.div hz using 1
      funext z
      simp [Fiber.qAct, Fiber.ZS, τ]
    have hm : Measurable (fun z : S.Skel × A =>
        ∑ u : LabeledRoute S.geom r a,
          (tableFiber S ij z.2.1.1).qAct u.selected u.perm
            (fun τ => u.R S.router τ z.1)
            (fun τ ω => f (u.1.toRoute.cells,u.2.rows.map Subtype.val)
              (uncode S h ij z.2,uncode S h ij (z.2.1,⟨τ,ω⟩))) σ z.2.2.paths) := by
      apply Finset.measurable_sum
      intro u _
      have hr : Measurable (fun Γ => u.R S.router σ Γ) :=
        measurable_const.ite (hroute _ _) measurable_const
      have hx : Measurable (fun z : S.Skel × A => (z.2,z.2.2.paths)) :=
        measurable_snd.prodMk (B14.measurable_paths.comp measurable_snd.snd)
      convert (hr.comp measurable_fst).mul ((hmarg u).comp hx) using 1
      funext z
      simp [Fiber.qAct]
    convert hm.comp measurable_subtype_coe using 1
    funext z
    dsimp only [tableMarkedAct]
    rw [z.2]
    rfl

end SFLean.Full.Contrib.CC01.Model.Move
