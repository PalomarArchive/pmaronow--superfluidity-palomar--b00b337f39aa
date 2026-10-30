module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Theorem 7.14, Steps 4–5: finite support and positive-term bounds

The routing list controls the number of active route pairs. All estimates used
here are explicit inputs of node A10.
-/
noncomputable section
open Finset
open scoped Classical
namespace SFLean.Surgery.A10
variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {RM : RouteMap G Skel}

lemma to_route_injective : Function.Injective (ActiveRoute.toRoute (G := G) (D := D)) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact Subtype.val_injective.list_map (congrArg Route.cells h)

lemma pair_injective : Function.Injective (fun p : ActiveRoute G D × ActiveRoute G D =>
    (some p.1.toRoute, some p.2.toRoute)) := by
  intro x y h
  apply Prod.ext
  · exact to_route_injective (Option.some.inj (congrArg Prod.fst h))
  · exact to_route_injective (Option.some.inj (congrArg Prod.snd h))

lemma list_encounter_le {R Rc : ℕ} {Cch : ℝ} {V B : Finset Cell} {Γ Γ' : Skel}
    (hc : H5c RM R Rc Cch Γ Γ' V B) {γ γ' : Route G}
    (hm : (some γ, some γ') ∈ routeList RM V B Γ Γ') :
    (JR R (some γ) (some γ') : ℝ) ≤
      encounter G R (RM.skelCells Γ) (RM.skelCells Γ') + Cch * Astar RM Rc V Γ Γ' := by
  obtain ⟨⟨B₁, B₂⟩, hB, heq⟩ := Finset.mem_image.mp hm
  have hsub := (Finset.mem_product.mp (Finset.mem_filter.mp hB).1)
  have h := hc.2.2 B₁ B₂ (Finset.mem_powerset.mp hsub.1) (Finset.mem_powerset.mp hsub.2)
  rw [show RM.route B₁ Γ = some γ from congrArg Prod.fst heq,
    show RM.route B₂ Γ' = some γ' from congrArg Prod.snd heq] at h
  exact h

lemma sigma_le_positive (R : ℕ) (Gcost η : ℝ) (a : Grp) (γ γ' : Route G)
    (σ : I ≃ J) (Γ Γ' : Skel) :
    routeSigma D RM R Gcost η a γ γ' σ Γ Γ' ≤
      ∑ ℓ : Labeling D γ a, ∑ ℓ' : Labeling D γ' a,
        (termII D RM R Gcost η ℓ ℓ' σ Γ Γ' + termOO D RM ℓ ℓ' σ Γ Γ') := by
  apply Finset.sum_le_sum
  intro ℓ _
  apply Finset.sum_le_sum
  intro ℓ' _
  have hio : 0 ≤ termIO D RM ℓ ℓ' σ Γ Γ' := by unfold termIO; split <;> positivity
  have hoi : 0 ≤ termOI D RM ℓ ℓ' σ Γ Γ' := by unfold termOI; split <;> positivity
  linarith

lemma epsilon_nonneg {Gcost lam η : ℝ} (hG : 0 ≤ Gcost) (hη : 0 ≤ η) :
    0 ≤ epsilon D.mstar Gcost lam η := by
  unfold epsilon C1
  positivity

lemma sigma_envelope (hgeom : GeomLaws G) (hrow : RowLaws D) (ha : H5a D RM)
    (hlabels : LemSurgeryLabelsStatement G D RM) (hstable : IndicatorStabilityStatement G D RM)
    {R Rc : ℕ} {Gcost lam η Cch : ℝ} (hR : 1 ≤ R) (hG : 1 ≤ Gcost)
    (hlam : 1 ≤ lam) (hη : 0 ≤ η) (hη' : η ≤ 1/2) (hM : (D.M : ℝ) ≤ lam*D.mstar)
    (a : Grp) (σ : I ≃ J) (Γ Γ' : Skel)
    (hc : H5c RM R Rc Cch Γ Γ' (vuln D a σ) (bad D a σ))
    (γ γ' : ActiveRoute G D) :
    routeSigma D RM R Gcost η a γ.toRoute γ'.toRoute σ Γ Γ' ≤
      if (some γ.toRoute, some γ'.toRoute) ∈ routeList RM (vuln D a σ) (bad D a σ) Γ Γ'
      then 2 * Real.exp (epsilon D.mstar Gcost lam η *
        (encounter G R (RM.skelCells Γ) (RM.skelCells Γ') +
          Cch*Astar RM Rc (vuln D a σ) Γ Γ')) else 0 := by
  have hb := hlabels hgeom hrow ha R Gcost lam η hR hG hlam hη hη' hM
    a γ.toRoute γ'.toRoute σ Γ Γ'
  have hd := sigma_le_positive (D := D) (RM := RM) R Gcost η a γ.toRoute γ'.toRoute σ Γ Γ'
  have hs := hstable hgeom R Rc Cch a σ Γ Γ' hc
  by_cases hm : (some γ.toRoute, some γ'.toRoute) ∈
      routeList RM (vuln D a σ) (bad D a σ) Γ Γ'
  · rw [if_pos hm]
    have he := list_encounter_le hc hm
    have hε := epsilon_nonneg (D := D) (lam := lam) (le_trans (by norm_num) hG) hη
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hε)
    split_ifs at hb with hi
    · simp only [mul_one] at hb
      exact hd.trans (hb.trans (mul_le_mul_of_nonneg_left hexp (by norm_num)))
    · simp only [mul_zero] at hb
      exact (hd.trans hb).trans (by positivity)
  · rw [if_neg hm]
    have hn : ¬ ((∃ (ℓ : Labeling D γ.toRoute a) (ℓ' : Labeling D γ'.toRoute a),
        indicatorII D RM ℓ ℓ' σ Γ Γ') ∨
        (∃ (ℓ : Labeling D γ.toRoute a) (ℓ' : Labeling D γ'.toRoute a),
        indicatorOO D RM ℓ ℓ' σ Γ Γ')) := by
      rintro (⟨ℓ, ℓ', hi⟩ | ⟨ℓ, ℓ', ho⟩)
      · exact hm ((hs ⟨γ, ℓ⟩ ⟨γ', ℓ'⟩).1 (Or.inl hi))
      · exact hm ((hs ⟨γ, ℓ⟩ ⟨γ', ℓ'⟩).1 (Or.inr (Or.inr (Or.inr ho))))
    rw [if_neg hn, mul_zero] at hb
    exact hd.trans hb

lemma sum_injective_envelope {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (hg : Function.Injective g) (L : Finset β) (C : ℝ) (hC : 0 ≤ C)
    (f : α → ℝ) (hf : ∀ x, f x ≤ if g x ∈ L then C else 0) :
    (∑ x : α, f x) ≤ (L.card : ℝ)*C := by
  let S : Finset α := Finset.univ.filter (fun x => g x ∈ L)
  have hcard : S.card ≤ L.card := Finset.card_le_card_of_injOn g
    (by intro x hx; exact (Finset.mem_filter.mp hx).2) hg.injOn
  calc
    (∑ x : α, f x) ≤ ∑ x : α, if g x ∈ L then C else 0 :=
      Finset.sum_le_sum (fun x _ => hf x)
    _ = (S.card : ℝ)*C := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rfl
    _ ≤ (L.card : ℝ)*C := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

lemma sum_pair_envelope (L : Finset (Option (Route G) × Option (Route G)))
    (C : ℝ) (hC : 0 ≤ C) (f : ActiveRoute G D → ActiveRoute G D → ℝ)
    (hf : ∀ γ γ', f γ γ' ≤ if (some γ.toRoute, some γ'.toRoute) ∈ L then C else 0) :
    (∑ γ : ActiveRoute G D, ∑ γ' : ActiveRoute G D, f γ γ') ≤ (L.card : ℝ) * C := by
  rw [← Fintype.sum_prod_type (fun p : ActiveRoute G D × ActiveRoute G D => f p.1 p.2)]
  exact sum_injective_envelope
    (fun p : ActiveRoute G D × ActiveRoute G D => (some p.1.toRoute, some p.2.toRoute))
    pair_injective L C hC (fun p => f p.1 p.2) (fun p => hf p.1 p.2)

end SFLean.Surgery.A10
