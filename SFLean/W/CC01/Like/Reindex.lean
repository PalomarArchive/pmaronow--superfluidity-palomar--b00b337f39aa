module

public import SFLean.Statements.Surgery.Analytic

@[expose] public section

noncomputable section
open MeasureTheory Finset Function
open scoped ENNReal NNReal Classical

set_option linter.unusedSectionVars false

namespace SFLean.Full.W.CC01.Like
open SFLean.Surgery

variable {I J I' J' C P Gp H : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']
  [DecidableEq C] [DecidableEq Gp] [MeasurableSpace P]

def pullRows (e : I ≃ I') (f : J ≃ J') (D : RowData I' J' C Gp) :
    RowData I J C Gp :=
  ⟨D.anch ∘ e, D.grp ∘ e, fun i j => D.A (e i) (f j), D.Λact, D.mstar, D.M⟩

def pullFiber (e : I ≃ I') (f : J ≃ J') (F : Fiber I' J' P) : Fiber I J P :=
  ⟨fun i j => F.K (e i) (f j), fun i j => F.permitted (e i) (f j),
    fun i k => F.ok (e i) (e k)⟩

def matching (e : I ≃ I') (f : J ≃ J') (σ : I ≃ J) : I' ≃ J' :=
  e.symm.trans (σ.trans f)

@[simp] theorem matching_apply (e : I ≃ I') (f : J ≃ J') (σ : I ≃ J) (i : I) :
    matching e f σ (e i) = f (σ i) := by simp [matching]

theorem count_pull (e : I ≃ I') (f : J ≃ J') (D : RowData I' J' C Gp)
    (a : Gp) (σ : I ≃ J) (v : C) :
    count (pullRows e f D) a σ v = count D a (matching e f σ) v := by
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa only [pullRows, Function.comp_apply, matching_apply] using hi
  · intro i _ k _ h
    exact e.injective h
  · intro i hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa only [pullRows, Function.comp_apply, matching, Equiv.trans_apply,
      Equiv.apply_symm_apply] using hi

theorem bad_pull (e : I ≃ I') (f : J ≃ J') (D : RowData I' J' C Gp)
    (a : Gp) (σ : I ≃ J) :
    bad (pullRows e f D) a σ = bad D a (matching e f σ) := by
  unfold bad
  simp only [count_pull]
  rfl

def labelEquiv (e : I ≃ I') (f : J ≃ J') (D : RowData I' J' C Gp)
    {g : CellGeom C} (γ : Route g) (a : Gp) :
    Labeling (pullRows e f D) γ a ≃ Labeling D γ a where
  toFun l k := ⟨e (l k).1, (l k).2⟩
  invFun l k := ⟨e.symm (l k).1, by simpa [pullRows] using (l k).2⟩
  left_inv l := by funext k; apply Subtype.ext; simp
  right_inv l := by funext k; apply Subtype.ext; simp

def routeEquiv (e : I ≃ I') (f : J ≃ J') (D : RowData I' J' C Gp)
    (g : CellGeom C) (a : Gp) :
    LabeledRoute g (pullRows e f D) a ≃ LabeledRoute g D a :=
  Equiv.sigmaCongrRight (fun γ => labelEquiv e f D γ.toRoute a)

theorem label_rows (e : I ≃ I') (f : J ≃ J') (D : RowData I' J' C Gp)
    {g : CellGeom C} {γ : Route g} {a : Gp} (l : Labeling (pullRows e f D) γ a) :
    (labelEquiv e f D γ a l).rows = l.rows.map e := by
  rw [Labeling.rows, Labeling.rows, List.map_ofFn]
  rfl

theorem swap_map (e : I ≃ I') (a b i : I) :
    e (Equiv.swap a b i) = Equiv.swap (e a) (e b) (e i) := by
  simp only [Equiv.swap_apply_def, e.injective.eq_iff]
  split_ifs <;> rfl

theorem formPerm_map (e : I ≃ I') (l : List I) (i : I) :
    (l.map e).formPerm (e i) = e (l.formPerm i) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.map_cons, List.formPerm_cons_cons, Equiv.Perm.mul_apply]
      rw [show (e b :: l.map e).formPerm (e i) = e ((b :: l).formPerm i) from ih i,
        swap_map]

theorem route_perm (e : I ≃ I') (f : J ≃ J') (D : RowData I' J' C Gp)
    {g : CellGeom C} {a : Gp} (u : LabeledRoute g (pullRows e f D) a) (i : I) :
    (routeEquiv e f D g a u).perm (e i) = e (u.perm i) := by
  change (labelEquiv e f D u.1.toRoute a u.2).rows.formPerm (e i) = _
  rw [label_rows, formPerm_map]
  rfl

theorem route_selected (e : I ≃ I') (f : J ≃ J') (D : RowData I' J' C Gp)
    {g : CellGeom C} {a : Gp} (u : LabeledRoute g (pullRows e f D) a) :
    (routeEquiv e f D g a u).selected = u.selected.image e := by
  change (labelEquiv e f D u.1.toRoute a u.2).rows.toFinset = _
  rw [label_rows]
  ext i
  simp [LabeledRoute.selected, Labeling.selected]

theorem rate_pull (e : I ≃ I') (f : J ≃ J') (D : RowData I' J' C Gp)
    {g : CellGeom C} {γ : Route g} {a : Gp} (l : Labeling (pullRows e f D) γ a)
    (σ : I ≃ J) : rate l σ = rate (labelEquiv e f D γ a l) (matching e f σ) := by
  unfold rate
  simp only [count_pull]
  apply Finset.prod_congr rfl
  intro k _
  change (if D.A (e (l k).1) (f (σ (l k).1)) then _ else 0) =
    (if D.A (e (l k).1) (matching e f σ (e (l k).1)) then _ else 0)
  rw [matching_apply]

theorem route_rate (e : I ≃ I') (f : J ≃ J') (D : RowData I' J' C Gp)
    {g : CellGeom C} (RM : RouteMap g H) {a : Gp}
    (u : LabeledRoute g (pullRows e f D) a) (σ : I ≃ J) (Γ : H) :
    u.R RM σ Γ = (routeEquiv e f D g a u).R RM (matching e f σ) Γ := by
  change (if _ then (rate u.2 σ : ℝ≥0∞) else 0) = _
  rw [bad_pull, rate_pull]
  rfl

theorem phi_pull (e : I ≃ I') (f : J ≃ J') (F : Fiber I' J' P)
    (U : Finset I) (ω : I' → P) :
    (pullFiber e f F).Φ U (ω ∘ e) = F.Φ (U.image e) ω := by
  have hp : (ω ∘ e) ∈ (pullFiber e f F).passSet U ↔ ω ∈ F.passSet (U.image e) := by
    simp only [Fiber.passSet, Set.mem_ofPred_eq, Finset.mem_image]
    constructor
    · intro h i hi k hk
      obtain ⟨j, hj, rfl⟩ := hi
      obtain ⟨l, rfl⟩ := e.surjective k
      exact h j hj l (fun h => hk (congrArg e h))
    · intro h i hi k hk
      exact h (e i) ⟨i, hi, rfl⟩ (e k) (fun h => hk (e.injective h))
  simp only [Fiber.Φ, Set.indicator_apply, Pi.one_apply]
  exact if_congr hp rfl rfl

theorem measurable_phi {K L : Type} [Fintype K] [DecidableEq K]
    (F : Fiber K L P) (hF : ∀ i k, i ≠ k → MeasurableSet (F.ok i k)) (U : Finset K) :
    Measurable (F.Φ U) := by
  apply measurable_const.indicator
  change MeasurableSet {ω : K → P | ∀ i ∈ U, ∀ k, k ≠ i → (ω i, ω k) ∈ F.ok i k}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk => ?_
  exact ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF i k (Ne.symm hk))

theorem normalizer_pull (e : I ≃ I') (f : J ≃ J') (F : Fiber I' J' P)
    (hF : ∀ i k, i ≠ k → MeasurableSet (F.ok i k))
    (hK : ∀ i j, IsFiniteMeasure (F.K i j))
    (σ : I ≃ J) (U : Finset I) (ω : I' → P) :
    (pullFiber e f F).ZS σ U (ω ∘ e) = F.ZS (matching e f σ) (U.image e) ω := by
  let (i : I') (j : J') : IsFiniteMeasure (F.K i j) := hK i j
  have hm := measurable_phi (pullFiber e f F)
    (fun i k hik => hF (e i) (e k) (fun h => hik (e.injective h))) U
  have h := (lmarginal_image (μ := fun i => F.K i (matching e f σ i))
    e.injective U hm ω).symm
  have hp : (fun z : I' → P => (pullFiber e f F).Φ U (z ∘ e)) = F.Φ (U.image e) :=
    funext (phi_pull e f F U)
  change lmarginal (fun i => F.K (e i) (f (σ i))) U
    ((pullFiber e f F).Φ U) (ω ∘ e) = _
  change lmarginal (fun i => F.K (e i) (matching e f σ (e i))) U
    ((pullFiber e f F).Φ U) (ω ∘ e) =
      lmarginal (fun i => F.K i (matching e f σ i)) (U.image e)
        (fun z => (pullFiber e f F).Φ U (z ∘ e)) ω at h
  rw [hp] at h
  simpa only [matching_apply, Fiber.ZS] using h

theorem matching_inverse_move (e : I ≃ I') (f : J ≃ J')
    (D : RowData I' J' C Gp) {g : CellGeom C} {a : Gp}
    (u : LabeledRoute g (pullRows e f D) a) (σ : I ≃ J) :
    matching e f (ract σ u.perm⁻¹) =
      ract (matching e f σ) (routeEquiv e f D g a u).perm⁻¹ := by
  ext i
  obtain ⟨j, rfl⟩ := e.surjective i
  have hi : (routeEquiv e f D g a u).perm⁻¹ (e j) = e (u.perm⁻¹ j) := by
    apply (routeEquiv e f D g a u).perm.injective
    simp only [route_perm]
    exact (Equiv.apply_symm_apply _ _).trans
      (congrArg e (Equiv.apply_symm_apply u.perm j)).symm
  simp only [ract, Equiv.trans_apply, matching_apply, hi]

theorem incoming_pull (e : I ≃ I') (f : J ≃ J') (D : RowData I' J' C Gp)
    (F : Fiber I' J' P) (hF : ∀ i k, i ≠ k → MeasurableSet (F.ok i k))
    (hK : ∀ i j, IsFiniteMeasure (F.K i j))
    {g : CellGeom C} (RM : RouteMap g H) {a : Gp}
    (u : LabeledRoute g (pullRows e f D) a) (Γ : H) (σ : I ≃ J) (ω : I' → P) :
    incoming (pullRows e f D) (pullFiber e f F) RM u Γ σ (ω ∘ e) =
      incoming D F RM (routeEquiv e f D g a u) Γ (matching e f σ) ω := by
  simp only [incoming, Fiber.cDens, route_rate e f D RM, normalizer_pull e f F hF hK,
    matching_inverse_move, ← route_selected]

theorem likelihood_pull (e : I ≃ I') (f : J ≃ J') (D : RowData I' J' C Gp)
    (F : Fiber I' J' P) (hF : ∀ i k, i ≠ k → MeasurableSet (F.ok i k))
    (hK : ∀ i j, IsFiniteMeasure (F.K i j))
    (g : CellGeom C) (RM : RouteMap g H) (a : Gp) (Γ : H)
    (σ : I ≃ J) (ω : I' → P) :
    likelihoodENN g (pullRows e f D) (pullFiber e f F) RM a Γ σ (ω ∘ e) =
      likelihoodENN g D F RM a Γ (matching e f σ) ω := by
  have ho : (∑ u : LabeledRoute g (pullRows e f D) a, u.R RM σ Γ) =
      ∑ u : LabeledRoute g D a, u.R RM (matching e f σ) Γ :=
    Fintype.sum_equiv (routeEquiv e f D g a) _ _
    (fun u => route_rate e f D RM u σ Γ)
  have hi : (∑ u : LabeledRoute g (pullRows e f D) a,
      incoming (pullRows e f D) (pullFiber e f F) RM u Γ σ (ω ∘ e)) =
      ∑ u : LabeledRoute g D a, incoming D F RM u Γ (matching e f σ) ω :=
    Fintype.sum_equiv (routeEquiv e f D g a) _ _
    (fun u => incoming_pull e f D F hF hK RM u Γ σ ω)
  exact congrArg₂ (fun x y : ℝ≥0∞ => (1 - x) + y) ho hi

end SFLean.Full.W.CC01.Like
