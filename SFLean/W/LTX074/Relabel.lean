module

public import SFLean.Proofs.Surgery.B14_Kernel

@[expose] public section

noncomputable section
open MeasureTheory Finset Function
open scoped ENNReal Classical

namespace SFLean.Full.W.LTX074

variable {I J I' J' C P G : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']
  [DecidableEq C] [MeasurableSpace P]

def relabelRows (D : SFLean.Surgery.RowData I J C ℕ) (r : I ≃ I') (s : J ≃ J') :
    SFLean.Surgery.RowData I' J' C ℕ where
  anch i := D.anch (r.symm i)
  grp i := D.grp (r.symm i)
  A i j := D.A (r.symm i) (s.symm j)
  Λact := D.Λact
  mstar := D.mstar
  M := D.M

def relabelFiber (F : SFLean.Surgery.Fiber I J P) (r : I ≃ I') (s : J ≃ J') :
    SFLean.Surgery.Fiber I' J' P where
  K i j := F.K (r.symm i) (s.symm j)
  permitted i j := F.permitted (r.symm i) (s.symm j)
  ok i k := F.ok (r.symm i) (r.symm k)

def relabelMatching (r : I ≃ I') (s : J ≃ J') (τ : I ≃ J) : I' ≃ J' :=
  (r.symm.trans τ).trans s

def relabelState (r : I ≃ I') (s : J ≃ J')
    (x : SFLean.Surgery.State I J P) : SFLean.Surgery.State I' J' P :=
  ⟨relabelMatching r s x.matching, x.paths ∘ r.symm⟩

theorem measurable_relabelState (r : I ≃ I') (s : J ≃ J') :
    Measurable (relabelState (P := P) r s) := by
  apply measurable_comap_iff.mpr
  let : MeasurableSpace (I' ≃ J') := ⊤
  apply Measurable.prodMk
  · exact SFLean.Surgery.B14.measurable_state
      (f := fun τ _ => relabelMatching r s τ) (fun _ => measurable_const)
  · apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply (r.symm i)).comp SFLean.Surgery.B14.measurable_paths

theorem relabel_count (D : SFLean.Surgery.RowData I J C ℕ)
    (r : I ≃ I') (s : J ≃ J') (a : ℕ) (τ : I ≃ J) (v : C) :
    SFLean.Surgery.count (relabelRows D r s) a (relabelMatching r s τ) v =
      SFLean.Surgery.count D a τ v := by
  unfold SFLean.Surgery.count
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  apply Fintype.card_congr
  exact
    { toFun := fun i => ⟨r.symm i.1, by simpa [relabelRows, relabelMatching] using i.2⟩
      invFun := fun i => ⟨r i.1, by simpa [relabelRows, relabelMatching] using i.2⟩
      left_inv := fun _ => by ext; simp
      right_inv := fun _ => by ext; simp }

theorem relabel_bad (D : SFLean.Surgery.RowData I J C ℕ)
    (r : I ≃ I') (s : J ≃ J') (a : ℕ) (τ : I ≃ J) :
    SFLean.Surgery.bad (relabelRows D r s) a (relabelMatching r s τ) =
      SFLean.Surgery.bad D a τ := by
  simp only [SFLean.Surgery.bad, relabel_count]
  rfl

theorem formPerm_map_equiv (r : I ≃ I') (l : List I) (i : I) :
    (l.map r).formPerm (r i) = r (l.formPerm i) := by
  induction l using List.twoStepInduction generalizing i with
  | nil => simp
  | singleton x => simp
  | cons_cons x y l _ ih =>
    rw [List.map_cons, List.map_cons, List.formPerm_cons_cons,
      List.formPerm_cons_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      ← List.map_cons, ih]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all

def relabelLabeling (D : SFLean.Surgery.RowData I J C ℕ)
    (r : I ≃ I') (s : J ≃ J') {g : SFLean.Surgery.CellGeom C}
    (γ : SFLean.Surgery.Route g) (a : ℕ) :
    SFLean.Surgery.Labeling D γ a ≃
      SFLean.Surgery.Labeling (relabelRows D r s) γ a where
  toFun l k := ⟨r (l k).1, by simpa [relabelRows] using (l k).2⟩
  invFun l k := ⟨r.symm (l k).1, (l k).2⟩
  left_inv l := by funext k; apply Subtype.ext; simp
  right_inv l := by funext k; apply Subtype.ext; simp

theorem relabel_labeling_rows (D : SFLean.Surgery.RowData I J C ℕ)
    (r : I ≃ I') (s : J ≃ J') {g : SFLean.Surgery.CellGeom C}
    {γ : SFLean.Surgery.Route g} {a : ℕ} (l : SFLean.Surgery.Labeling D γ a) :
    (relabelLabeling D r s γ a l).rows = l.rows.map r := by
  simp only [SFLean.Surgery.Labeling.rows, List.map_ofFn]
  rfl

theorem relabel_labeling_selected (D : SFLean.Surgery.RowData I J C ℕ)
    (r : I ≃ I') (s : J ≃ J') {g : SFLean.Surgery.CellGeom C}
    {γ : SFLean.Surgery.Route g} {a : ℕ} (l : SFLean.Surgery.Labeling D γ a) :
    (relabelLabeling D r s γ a l).selected = l.selected.image r := by
  ext i
  simp [SFLean.Surgery.Labeling.selected, relabel_labeling_rows]

theorem relabel_labeling_perm (D : SFLean.Surgery.RowData I J C ℕ)
    (r : I ≃ I') (s : J ≃ J') {g : SFLean.Surgery.CellGeom C}
    {γ : SFLean.Surgery.Route g} {a : ℕ} (l : SFLean.Surgery.Labeling D γ a)
    (i : I) :
    (relabelLabeling D r s γ a l).perm (r i) = r (l.perm i) := by
  simpa only [SFLean.Surgery.Labeling.perm, relabel_labeling_rows] using
    formPerm_map_equiv r l.rows i

theorem relabel_rate (D : SFLean.Surgery.RowData I J C ℕ)
    (r : I ≃ I') (s : J ≃ J') {g : SFLean.Surgery.CellGeom C}
    {γ : SFLean.Surgery.Route g} {a : ℕ} (l : SFLean.Surgery.Labeling D γ a)
    (τ : I ≃ J) :
    SFLean.Surgery.rate (relabelLabeling D r s γ a l) (relabelMatching r s τ) =
      SFLean.Surgery.rate l τ := by
  unfold SFLean.Surgery.rate
  congr 1
  funext k
  rw [relabel_count]
  change (if D.A (r.symm (r (l k).val))
    (s.symm (s (τ (r.symm (r (l k).val))))) then _ else _) = _
  simp

def relabelLabeledRoute (g : SFLean.Surgery.CellGeom C)
    (D : SFLean.Surgery.RowData I J C ℕ) (r : I ≃ I') (s : J ≃ J') (a : ℕ) :
    SFLean.Surgery.LabeledRoute g D a ≃
      SFLean.Surgery.LabeledRoute g (relabelRows D r s) a :=
  Equiv.sigmaCongrRight fun γ => relabelLabeling D r s γ.toRoute a

theorem relabel_route_rate (g : SFLean.Surgery.CellGeom C)
    (D : SFLean.Surgery.RowData I J C ℕ) (r : I ≃ I') (s : J ≃ J')
    (RM : SFLean.Surgery.RouteMap g G) (a : ℕ)
    (u : SFLean.Surgery.LabeledRoute g D a) (τ : I ≃ J) (Γ : G) :
    (relabelLabeledRoute g D r s a u).R RM (relabelMatching r s τ) Γ =
      u.R RM τ Γ := by
  change SFLean.Surgery.selRate RM
    (relabelLabeling D r s u.1.toRoute a u.2) (relabelMatching r s τ) Γ = _
  simp only [SFLean.Surgery.selRate, relabel_bad, relabel_rate]
  rfl

theorem relabel_phi (F : SFLean.Surgery.Fiber I J P) (r : I ≃ I') (s : J ≃ J')
    (S : Finset I) (ω : I' → P) :
    (relabelFiber F r s).Φ (S.image r) ω = F.Φ S (ω ∘ r) := by
  have he : ω ∈ (relabelFiber F r s).passSet (S.image r) ↔
      ω ∘ r ∈ F.passSet S := by
    simp only [SFLean.Surgery.Fiber.passSet, Set.mem_setOf_eq, Finset.mem_image,
      relabelFiber, Function.comp_apply]
    constructor
    · intro h i hi k hk
      simpa using h (r i) ⟨i, hi, rfl⟩ (r k) (fun he => hk (r.injective he))
    · rintro h _ ⟨i, hi, rfl⟩ k hk
      simpa using h i hi (r.symm k) (fun he => hk (by rw [← he]; simp))
  simp only [SFLean.Surgery.Fiber.Φ, Set.indicator_apply, Pi.one_apply, he]

theorem relabel_marginal (F : SFLean.Surgery.Fiber I J P)
    (hF : SFLean.Surgery.FiberLaws F) (r : I ≃ I') (s : J ≃ J')
    (τ : I ≃ J) (S : Finset I) (f : (I → P) → ℝ≥0∞) (hf : Measurable f)
    (ω : I' → P) :
    lmarginal (fun i => (relabelFiber F r s).K i (relabelMatching r s τ i))
        (S.image r) (fun z => f (z ∘ r)) ω =
      lmarginal (fun i => F.K i (τ i)) S f (ω ∘ r) := by
  letI (i : I') := hF.1 (r.symm i) (τ (r.symm i))
  have h := lmarginal_image
    (μ := fun i => F.K (r.symm i) (τ (r.symm i))) r.injective S hf ω
  simpa [relabelFiber, relabelMatching, Function.comp_def] using h

theorem relabel_ZS (F : SFLean.Surgery.Fiber I J P)
    (hF : SFLean.Surgery.FiberLaws F) (r : I ≃ I') (s : J ≃ J')
    (τ : I ≃ J) (S : Finset I) (ω : I' → P) :
    (relabelFiber F r s).ZS (relabelMatching r s τ) (S.image r) ω =
      F.ZS τ S (ω ∘ r) := by
  unfold SFLean.Surgery.Fiber.ZS
  rw [show (relabelFiber F r s).Φ (S.image r) =
    (fun ω => F.Φ S (ω ∘ r)) from funext (relabel_phi F r s S)]
  exact relabel_marginal F hF r s τ S _ (SFLean.Surgery.B14.measurable_phi F hF S) ω

theorem relabel_qAct (F : SFLean.Surgery.Fiber I J P)
    (hF : SFLean.Surgery.FiberLaws F) (r : I ≃ I') (s : J ≃ J')
    (S : Finset I) (π : Equiv.Perm I) (π' : Equiv.Perm I')
    (hπ : ∀ i, π' (r i) = r (π i)) (rt : (I' ≃ J') → ℝ≥0∞)
    (f : SFLean.Surgery.State I J P → ℝ≥0∞) (hf : Measurable f)
    (σ : I ≃ J) (ω : I' → P) :
    (relabelFiber F r s).qAct (S.image r) π' rt
        (fun τ z => f (relabelState r.symm s.symm ⟨τ, z⟩))
        (relabelMatching r s σ) ω =
      F.qAct S π (fun τ => rt (relabelMatching r s τ))
        (fun τ z => f ⟨τ,z⟩) σ (ω ∘ r) := by
  have hr : SFLean.Surgery.ract (relabelMatching r s σ) π' =
      relabelMatching r s (SFLean.Surgery.ract σ π) := by
    ext i
    obtain ⟨i, rfl⟩ := r.surjective i
    simp [SFLean.Surgery.ract, relabelMatching, hπ]
  have hinv (τ : I ≃ J) (z : I' → P) :
      relabelState r.symm s.symm ⟨relabelMatching r s τ, z⟩ =
        (⟨τ,z ∘ r⟩ : SFLean.Surgery.State I J P) := by
    change SFLean.Surgery.State.mk _ _ = SFLean.Surgery.State.mk _ _
    congr 1
    ext i
    simp [relabelState, relabelMatching]
  unfold SFLean.Surgery.Fiber.qAct
  rw [hr, relabel_ZS F hF]
  simp_rw [hinv, relabel_phi]
  rw [relabel_marginal F hF r s _ S
    (fun z => F.Φ S z * f ⟨SFLean.Surgery.ract σ π,z⟩)
    ((SFLean.Surgery.B14.measurable_phi F hF S).mul
      (hf.comp (SFLean.Surgery.B14.measurable_mk _ measurable_id)))]

theorem relabel_action (g : SFLean.Surgery.CellGeom C)
    (D : SFLean.Surgery.RowData I J C ℕ) (F : SFLean.Surgery.Fiber I J P)
    (hF : SFLean.Surgery.FiberLaws F) (r : I ≃ I') (s : J ≃ J')
    (RM : SFLean.Surgery.RouteMap g G) (a : ℕ) (Γ : G)
    (f : SFLean.Surgery.State I J P → ℝ≥0∞) (hf : Measurable f)
    (σ : I ≃ J) (ω : I' → P) :
    (∑ u : SFLean.Surgery.LabeledRoute g (relabelRows D r s) a,
      (relabelFiber F r s).qAct u.selected u.perm (fun τ => u.R RM τ Γ)
        (fun τ z => f (relabelState r.symm s.symm ⟨τ,z⟩))
        (relabelMatching r s σ) ω) =
    ∑ u : SFLean.Surgery.LabeledRoute g D a,
      F.qAct u.selected u.perm (fun τ => u.R RM τ Γ)
        (fun τ z => f ⟨τ,z⟩) σ (ω ∘ r) := by
  rw [← (relabelLabeledRoute g D r s a).sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  change (relabelFiber F r s).qAct
    (relabelLabeling D r s u.1.toRoute a u.2).selected
    (relabelLabeling D r s u.1.toRoute a u.2).perm _ _ _ _ = _
  rw [relabel_labeling_selected, relabel_qAct F hF r s _ u.perm _
    (relabel_labeling_perm D r s u.2) _ f hf]
  congr 1
  funext τ
  exact relabel_route_rate g D r s RM a u τ Γ

end SFLean.Full.W.LTX074
