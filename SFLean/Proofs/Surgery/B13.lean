module

public import SFLean.Proofs.Surgery.B13_Mean
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Theorem 7.14, Steps 1–2: the finite signed expansion

Source: `06-surgery.tex`, lines 569–581, display (7.21).
The three easy identities and four-matching comparison are explicit premises.
Signed terms are converted to reals only after their finiteness is proved.
-/
noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem b13_selRate_ne_top {G : CellGeom Cell} {D : RowData I J Cell Grp}
    (RM : RouteMap G Skel) {a : Grp} (u : LabeledRoute G D a) (σ : I ≃ J) (Γ : Skel) :
    u.R RM σ Γ ≠ ⊤ := by
  unfold LabeledRoute.R selRate
  split <;> simp

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem b13_sel_product {G : CellGeom Cell} {D : RowData I J Cell Grp}
    (RM : RouteMap G Skel) {a b : Grp} {γ γ' : Route G}
    (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' b) (σ τ : I ≃ J) (Γ Γ' : Skel) :
    (selRate RM ℓ σ Γ * selRate RM ℓ' τ Γ').toReal =
      if RM.route (bad D a σ) Γ = some γ ∧ RM.route (bad D b τ) Γ' = some γ' then
        (rate ℓ σ : ℝ) * (rate ℓ' τ : ℝ) else 0 := by
  by_cases h : RM.route (bad D a σ) Γ = some γ <;>
    by_cases h' : RM.route (bad D b τ) Γ' = some γ' <;>
      simp [selRate, h, h', ENNReal.toReal_mul]

theorem b13_termII {G : CellGeom Cell} {D : RowData I J Cell Grp}
    (RM : RouteMap G Skel) (p : ComparisonData) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J) (Γ Γ' : Skel) :
    termII D RM p.R p.G p.ηloc u.2 v.2 σ Γ Γ' =
      (p.G ^ (u.selected ∩ v.selected).card *
        encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))) *
      (u.R RM (ract σ v.perm) Γ * v.R RM (ract σ (conjugate u.perm v.perm)) Γ').toReal := by
  rcases u with ⟨γ, ℓ⟩
  rcases v with ⟨γ', ℓ'⟩
  simp only [termII, LabeledRoute.R, b13_sel_product, indicatorII,
    LabeledRoute.selected, LabeledRoute.perm, mul_ite, mul_zero, ← mul_assoc]
  exact (ite_eq_ite _ _ _).2 trivial

theorem b13_termIO {G : CellGeom Cell} {D : RowData I J Cell Grp}
    (RM : RouteMap G Skel) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J) (Γ Γ' : Skel) :
    termIO D RM u.2 v.2 σ Γ Γ' =
      (u.R RM σ Γ * v.R RM (ract σ u.perm) Γ').toReal := by
  simp only [termIO, LabeledRoute.R, b13_sel_product, indicatorIO, LabeledRoute.perm]
  exact (ite_eq_ite _ _ _).2 trivial

theorem b13_termOI {G : CellGeom Cell} {D : RowData I J Cell Grp}
    (RM : RouteMap G Skel) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J) (Γ Γ' : Skel) :
    termOI D RM u.2 v.2 σ Γ Γ' =
      (u.R RM (ract σ v.perm) Γ * v.R RM σ Γ').toReal := by
  simp only [termOI, LabeledRoute.R, b13_sel_product, indicatorOI, LabeledRoute.perm]
  exact (ite_eq_ite _ _ _).2 trivial

theorem b13_termOO {G : CellGeom Cell} {D : RowData I J Cell Grp}
    (RM : RouteMap G Skel) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J) (Γ Γ' : Skel) :
    termOO D RM u.2 v.2 σ Γ Γ' = (u.R RM σ Γ * v.R RM σ Γ').toReal := by
  simp only [termOO, LabeledRoute.R, b13_sel_product, indicatorOO]
  exact (ite_eq_ite _ _ _).2 trivial

theorem b13_pair_expansion (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData)
    (hEasy : LemSurgeryEasyStatement G D F RM p)
    (hFour : FourMatchingsStatement G D F RM p)
    (hGood : GoodFiber G D F RM p) (hcmp : ComparisonParameters p)
    (hball : BallBound G p.Rint p.Cint) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (Γ Γ' : Skel) :
    PairFinite D F RM u v Γ Γ' ∧
    signedPair D F RM u v Γ Γ' ≤ F.matchingMean (fun σ =>
      termII D RM p.R p.G p.ηloc u.2 v.2 σ Γ Γ' - termIO D RM u.2 v.2 σ Γ Γ' -
        termOI D RM u.2 v.2 σ Γ Γ' + termOO D RM u.2 v.2 σ Γ Γ') := by
  have hbase : FiberBase F := hGood.1.2.2
  let fii := fun σ => u.R RM (ract σ v.perm) Γ *
    v.R RM (ract σ (conjugate u.perm v.perm)) Γ'
  let fio := fun σ => u.R RM σ Γ * v.R RM (ract σ u.perm) Γ'
  let foi := fun σ => u.R RM (ract σ v.perm) Γ * v.R RM σ Γ'
  let foo := fun σ => u.R RM σ Γ * v.R RM σ Γ'
  have hfin (σ τ : I ≃ J) : u.R RM σ Γ * v.R RM τ Γ' ≠ ⊤ :=
    ENNReal.mul_ne_top (b13_selRate_ne_top RM u σ Γ) (b13_selRate_ne_top RM v τ Γ')
  have hfii : ∀ σ, fii σ ≠ ⊤ := fun σ => hfin _ _
  have hfio : ∀ σ, fio σ ≠ ⊤ := fun σ => hfin _ _
  have hfoi : ∀ σ, foi σ ≠ ⊤ := fun σ => hfin _ _
  have hfoo : ∀ σ, foo σ ≠ ⊤ := fun σ => hfin _ _
  let c := p.G ^ (u.selected ∩ v.selected).card *
    encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))
  have hG : 0 ≤ p.G := by unfold ComparisonData.G; positivity
  have hη : (p.ηloc : ℝ) ≤ 1/2 := by exact_mod_cast hcmp.2
  have hbaseLoss : 0 ≤ 1 - (p.ηloc : ℝ) := by linarith
  have hc : 0 ≤ c := mul_nonneg (pow_nonneg hG _) (by
    unfold encounterLoss
    exact inv_nonneg.mpr (pow_nonneg hbaseLoss _))
  have hii := hFour hGood hcmp hball a b u v Γ Γ'
  change F.ip (incoming D F RM u Γ) (incoming D F RM v Γ') ≤
    ENNReal.ofReal c * F.mean (fun σ _ => fii σ) at hii
  have hright : ENNReal.ofReal c * F.mean (fun σ _ => fii σ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (b13_mean_matching_ne_top F hbase fii hfii)
  obtain ⟨heio, heoi, heoo⟩ := hEasy hGood a b u v Γ Γ'
  have hfinite : PairFinite D F RM u v Γ Γ' := by
    refine ⟨ne_top_of_le_ne_top hright hii, ?_, ?_, ?_⟩
    · rw [heio]
      exact b13_mean_matching_ne_top F hbase fio hfio
    · rw [heoi]
      exact b13_mean_matching_ne_top F hbase foi hfoi
    · rw [heoo]
      exact b13_mean_matching_ne_top F hbase foo hfoo
  have hiir := ENNReal.toReal_mono hright hii
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    b13_mean_matching_toReal F hbase fii hfii] at hiir
  have hior : (F.ip (incoming D F RM u Γ) (outgoing D RM v Γ')).toReal =
      F.matchingMean (fun σ => (fio σ).toReal) := by
    rw [heio, b13_mean_matching_toReal F hbase fio hfio]
  have hoir : (F.ip (outgoing D RM u Γ) (incoming D F RM v Γ')).toReal =
      F.matchingMean (fun σ => (foi σ).toReal) := by
    rw [heoi, b13_mean_matching_toReal F hbase foi hfoi]
  have hoor : (F.ip (outgoing D RM u Γ) (outgoing D RM v Γ')).toReal =
      F.matchingMean (fun σ => (foo σ).toReal) := by
    rw [heoo, b13_mean_matching_toReal F hbase foo hfoo]
  refine ⟨hfinite, ?_⟩
  unfold signedPair
  rw [hior, hoir, hoor]
  calc
    _ ≤ c * F.matchingMean (fun σ => (fii σ).toReal) -
        F.matchingMean (fun σ => (fio σ).toReal) -
        F.matchingMean (fun σ => (foi σ).toReal) +
        F.matchingMean (fun σ => (foo σ).toReal) := by linarith
    _ = _ := by
      simp_rw [b13_termII, b13_termIO, b13_termOI, b13_termOO]
      rw [b13_matchingMean_four, b13_matchingMean_const_mul]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem b13_regroup (G : CellGeom Cell) (D : RowData I J Cell Grp) (a : Grp)
    (f : LabeledRoute G D a → LabeledRoute G D a → ℝ) :
    (∑ u, ∑ v, f u v) =
      ∑ γ : ActiveRoute G D, ∑ γ' : ActiveRoute G D,
        ∑ ℓ : Labeling D γ.toRoute a, ∑ ℓ' : Labeling D γ'.toRoute a,
          f ⟨γ, ℓ⟩ ⟨γ', ℓ'⟩ := by
  change ((Σ γ : ActiveRoute G D, Labeling D γ.toRoute a) →
    (Σ γ : ActiveRoute G D, Labeling D γ.toRoute a) → ℝ) at f
  change (∑ u : Σ γ : ActiveRoute G D, Labeling D γ.toRoute a,
    ∑ v : Σ γ : ActiveRoute G D, Labeling D γ.toRoute a, f u v) = _
  simp_rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro γ _
  exact Finset.sum_comm

/-- Theorem 7.14, Steps 1–2: the exact frozen B13 contract. -/
theorem node_b13 (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : NodeB13Statement G D F RM p := by
  intro hEasy _hL2 hFour hGood hcmp hball a Γ Γ'
  have hp := fun (u v : LabeledRoute G D a) =>
    b13_pair_expansion G D F RM p hEasy hFour hGood hcmp hball u v Γ Γ'
  refine ⟨fun u v => (hp u v).1, ?_⟩
  calc
    _ ≤ ∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D a,
        F.matchingMean (fun σ =>
          termII D RM p.R p.G p.ηloc u.2 v.2 σ Γ Γ' - termIO D RM u.2 v.2 σ Γ Γ' -
            termOI D RM u.2 v.2 σ Γ Γ' + termOO D RM u.2 v.2 σ Γ Γ') :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (hp u v).2
    _ = F.matchingMean (fun σ => ∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D a,
          (termII D RM p.R p.G p.ηloc u.2 v.2 σ Γ Γ' - termIO D RM u.2 v.2 σ Γ Γ' -
            termOI D RM u.2 v.2 σ Γ Γ' + termOO D RM u.2 v.2 σ Γ Γ')) := by
      simp_rw [b13_matchingMean_sum]
    _ = _ := by
      apply congrArg (Fiber.matchingMean F)
      funext σ
      rw [b13_regroup]
      rfl

end SFLean.Surgery
