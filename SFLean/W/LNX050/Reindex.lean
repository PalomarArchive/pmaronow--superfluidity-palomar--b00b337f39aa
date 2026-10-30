module

public import SFLean.Statements.Surgery.Analytic

@[expose] public section

noncomputable section
open MeasureTheory Finset Function
open scoped ENNReal Classical

namespace SFLean.Full.W.LNX050
open SFLean.Surgery

variable {I J I' J' Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

def reRows (e : I' ≃ I) (d : J' ≃ J) (D : RowData I J Cell Grp) :
    RowData I' J' Cell Grp :=
  ⟨D.anch ∘ e, D.grp ∘ e, fun i j => D.A (e i) (d j), D.Λact, D.mstar, D.M⟩

def reFiber (e : I' ≃ I) (d : J' ≃ J) (F : Fiber I J P) : Fiber I' J' P :=
  ⟨fun i j => F.K (e i) (d j), fun i j => F.permitted (e i) (d j),
    fun i k => F.ok (e i) (e k)⟩

def reMatching (e : I' ≃ I) (d : J' ≃ J) (τ : I ≃ J) : I' ≃ J' :=
  e.trans (τ.trans d.symm)

theorem re_count (e : I' ≃ I) (d : J' ≃ J) (D : RowData I J Cell Grp)
    (a : Grp) (τ : I ≃ J) (v : Cell) :
    count (reRows e d D) a (reMatching e d τ) v = count D a τ v := by
  unfold count
  apply Finset.card_nbij e
  · intro i hi
    simpa [reRows, reMatching] using hi
  · exact fun _ _ _ _ h => e.injective h
  · intro i hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    simpa [reRows, reMatching] using hi

theorem re_bad (e : I' ≃ I) (d : J' ≃ J) (D : RowData I J Cell Grp)
    (a : Grp) (τ : I ≃ J) :
    bad (reRows e d D) a (reMatching e d τ) = bad D a τ := by
  unfold bad
  simp only [re_count]
  rfl

def reLabel (e : I' ≃ I) (d : J' ≃ J) (D : RowData I J Cell Grp)
    {G : CellGeom Cell} (γ : Route G) (a : Grp) :
    Labeling D γ a ≃ Labeling (reRows e d D) γ a where
  toFun l k := ⟨e.symm (l k).1, by simpa [reRows] using (l k).2⟩
  invFun l k := ⟨e (l k).1, (l k).2⟩
  left_inv l := by funext k; apply Subtype.ext; simp
  right_inv l := by funext k; apply Subtype.ext; simp

theorem reLabel_rows (e : I' ≃ I) (d : J' ≃ J) (D : RowData I J Cell Grp)
    {G : CellGeom Cell} {γ : Route G} {a : Grp} (l : Labeling D γ a) :
    (reLabel e d D γ a l).rows = l.rows.map e.symm := by
  simp only [Labeling.rows, List.map_ofFn]
  rfl

theorem formPerm_map_equiv {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (l : List A) (i : A) :
    (l.map e).formPerm (e i) = e (l.formPerm i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.map_cons, List.formPerm_cons_cons, Equiv.Perm.mul_apply]
      simp only [List.map_cons] at ih
      rw [ih, ← e.injective.map_swap]

theorem reLabel_perm (e : I' ≃ I) (d : J' ≃ J) (D : RowData I J Cell Grp)
    {G : CellGeom Cell} {γ : Route G} {a : Grp} (l : Labeling D γ a) (i : I') :
    (reLabel e d D γ a l).perm i = e.symm (l.perm (e i)) := by
  rw [Labeling.perm, reLabel_rows]
  simpa only [Equiv.symm_apply_apply, Labeling.perm] using
    formPerm_map_equiv e.symm l.rows (e i)

theorem reLabel_selected (e : I' ≃ I) (d : J' ≃ J) (D : RowData I J Cell Grp)
    {G : CellGeom Cell} {γ : Route G} {a : Grp} (l : Labeling D γ a) :
    (reLabel e d D γ a l).selected = l.selected.image e.symm := by
  rw [Labeling.selected, reLabel_rows]
  ext i
  simp [Labeling.selected]

theorem reLabel_rate (e : I' ≃ I) (d : J' ≃ J) (D : RowData I J Cell Grp)
    {G : CellGeom Cell} {γ : Route G} {a : Grp} (l : Labeling D γ a) (τ : I ≃ J) :
    rate (reLabel e d D γ a l) (reMatching e d τ) = rate l τ := by
  unfold rate
  simp only [re_count]
  apply Finset.prod_congr rfl
  intro k _
  change (if D.A (e (e.symm (l k).1))
    (d (d.symm (τ (e (e.symm (l k).1))))) then _ else _) = _
  simp only [Equiv.apply_symm_apply]

def reLabeledRoute (e : I' ≃ I) (d : J' ≃ J) (G : CellGeom Cell)
    (D : RowData I J Cell Grp) (a : Grp) :
    LabeledRoute G D a ≃ LabeledRoute G (reRows e d D) a :=
  Equiv.sigmaCongrRight fun γ => reLabel e d D γ.toRoute a

theorem reLabeledRoute_R (e : I' ≃ I) (d : J' ≃ J) (G : CellGeom Cell)
    (D : RowData I J Cell Grp) (RM : RouteMap G Skel) (a : Grp)
    (u : LabeledRoute G D a) (τ : I ≃ J) (Γ : Skel) :
    (reLabeledRoute e d G D a u).R RM (reMatching e d τ) Γ = u.R RM τ Γ := by
  change selRate RM (reLabel e d D u.1.toRoute a u.2) (reMatching e d τ) Γ = _
  simp only [selRate, re_bad, reLabel_rate]
  rfl

theorem rePhi (e : I' ≃ I) (d : J' ≃ J) (F : Fiber I J P)
    (s : Finset I) (x : I' → P) :
    (reFiber e d F).Φ (s.image e.symm) x = F.Φ s (x ∘ e.symm) := by
  have he : x ∈ (reFiber e d F).passSet (s.image e.symm) ↔
      (x ∘ e.symm) ∈ F.passSet s := by
    constructor
    · intro h i hi k hki
      simpa [reFiber, Function.comp_def] using
        h (e.symm i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩) (e.symm k)
          (fun hh => hki (e.symm.injective hh))
    · intro h i hi k hki
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      simpa [reFiber] using h j hj (e k)
        (fun hh => hki (by simpa using congrArg e.symm hh))
  simp only [Fiber.Φ, Set.indicator_apply, Pi.one_apply, he]

theorem measurablePhi (F : Fiber I J P)
    (hF : ∀ i k, i ≠ k → MeasurableSet (F.ok i k)) (s : Finset I) :
    Measurable (F.Φ s) := by
  apply measurable_const.indicator
  have he : F.passSet s = ⋂ i ∈ s, ⋂ k, ⋂ (_ : k ≠ i),
      {x : I → P | (x i, x k) ∈ F.ok i k} := by
    ext x
    simp [Fiber.passSet]
  rw [he]
  exact MeasurableSet.biInter (Set.to_countable _) fun i _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun hki =>
      ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF i k hki.symm)

theorem reZS (e : I' ≃ I) (d : J' ≃ J) (F : Fiber I J P)
    (hfin : ∀ i j, IsFiniteMeasure (F.K i j))
    (hF : ∀ i k, i ≠ k → MeasurableSet (F.ok i k))
    (τ : I ≃ J) (s : Finset I) (x : I → P) :
    (reFiber e d F).ZS (reMatching e d τ) (s.image e.symm) (x ∘ e) = F.ZS τ s x := by
  letI := hfin
  have he : (reFiber e d F).Φ (s.image e.symm) = F.Φ s ∘ (· ∘ e.symm) := by
    funext y
    exact rePhi e d F s y
  unfold Fiber.ZS
  rw [he]
  simpa [reFiber, reMatching, Function.comp_def] using
    (lmarginal_image (X := fun _ : I' => P) (μ := fun i => F.K (e i) (τ (e i)))
      e.symm.injective s (measurablePhi F hF s) (x ∘ e))

theorem reLabel_perm_inv (e : I' ≃ I) (d : J' ≃ J) (D : RowData I J Cell Grp)
    {G : CellGeom Cell} {γ : Route G} {a : Grp} (l : Labeling D γ a) (i : I') :
    (reLabel e d D γ a l).perm⁻¹ i = e.symm (l.perm⁻¹ (e i)) := by
  apply (reLabel e d D γ a l).perm.injective
  change (reLabel e d D γ a l).perm ((reLabel e d D γ a l).perm.symm i) = _
  rw [Equiv.apply_symm_apply, reLabel_perm]
  simp

theorem re_ract (e : I' ≃ I) (d : J' ≃ J) (D : RowData I J Cell Grp)
    {G : CellGeom Cell} {γ : Route G} {a : Grp} (l : Labeling D γ a) (τ : I ≃ J) :
    ract (reMatching e d τ) (reLabel e d D γ a l).perm⁻¹ =
      reMatching e d (ract τ l.perm⁻¹) := by
  ext i
  simp [ract, reMatching, reLabel_perm_inv]

theorem reIncoming (e : I' ≃ I) (d : J' ≃ J) (G : CellGeom Cell)
    (D : RowData I J Cell Grp) (F : Fiber I J P)
    (hfin : ∀ i j, IsFiniteMeasure (F.K i j))
    (hF : ∀ i k, i ≠ k → MeasurableSet (F.ok i k))
    (RM : RouteMap G Skel) (a : Grp) (u : LabeledRoute G D a)
    (τ : I ≃ J) (Γ : Skel) (x : I → P) :
    incoming (reRows e d D) (reFiber e d F) RM (reLabeledRoute e d G D a u)
      Γ (reMatching e d τ) (x ∘ e) = incoming D F RM u Γ τ x := by
  unfold incoming Fiber.cDens
  change ((reLabeledRoute e d G D a u).R RM
    (ract (reMatching e d τ) (reLabel e d D u.1.toRoute a u.2).perm⁻¹) Γ *
      (reFiber e d F).ZS
        (ract (reMatching e d τ) (reLabel e d D u.1.toRoute a u.2).perm⁻¹)
        (reLabel e d D u.1.toRoute a u.2).selected (x ∘ e) /
      (reFiber e d F).ZS (reMatching e d τ)
        (reLabel e d D u.1.toRoute a u.2).selected (x ∘ e)) = _
  rw [re_ract, reLabeledRoute_R, reLabel_selected,
    reZS e d F hfin hF, reZS e d F hfin hF]
  rfl

theorem reLikelihood (e : I' ≃ I) (d : J' ≃ J) (G : CellGeom Cell)
    (D : RowData I J Cell Grp) (F : Fiber I J P)
    (hfin : ∀ i j, IsFiniteMeasure (F.K i j))
    (hF : ∀ i k, i ≠ k → MeasurableSet (F.ok i k))
    (RM : RouteMap G Skel) (a : Grp) (Γ : Skel) (τ : I ≃ J) (x : I → P) :
    likelihoodENN G (reRows e d D) (reFiber e d F) RM a Γ (reMatching e d τ) (x ∘ e) =
      likelihoodENN G D F RM a Γ τ x := by
  unfold likelihoodENN
  apply congrArg₂ (fun x y : ℝ≥0∞ => (1-x)+y)
  · exact (Fintype.sum_equiv (reLabeledRoute e d G D a) _ _
      (fun u => (reLabeledRoute_R e d G D RM a u τ Γ).symm)).symm
  · exact (Fintype.sum_equiv (reLabeledRoute e d G D a) _ _
      (fun u => (reIncoming e d G D F hfin hF RM a u τ Γ x).symm)).symm

end SFLean.Full.W.LNX050
