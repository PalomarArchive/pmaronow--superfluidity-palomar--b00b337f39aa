module

public import SFLean.Full.Routes.Splits
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.ProdSigma

@[expose] public section

open scoped Classical

namespace SFLean.Full.W.RTW107

open SFLean.Full.Routes

theorem encounter_eq_filtered_product_length {K : ℕ} (R : ℕ)
    (P Q : List (Cell K)) :
    encounter R P Q =
      ((P ×ˢ Q).filter fun e : Cell K × Cell K => Routes.dist e.1 e.2 ≤ R).length := by
  induction P with
  | nil => simp [encounter]
  | cons x P ih =>
    simp [encounter, List.product_cons, List.filter_map] at ih ⊢
    exact congrArg ((Q.filter fun y => Routes.dist x y ≤ R).length + ·) ih

theorem encounter_eq_pair_card {K : ℕ} (R : ℕ) (P Q : List (Cell K))
    (hP : P.Nodup) (hQ : Q.Nodup) :
    encounter R P Q =
      ((P.toFinset ×ˢ Q.toFinset).filter
        fun e : Cell K × Cell K => Routes.dist e.1 e.2 ≤ R).card := by
  rw [encounter_eq_filtered_product_length]
  have heq : ((P ×ˢ Q).filter
      fun e : Cell K × Cell K => Routes.dist e.1 e.2 ≤ R).toFinset =
      (P.toFinset ×ˢ Q.toFinset).filter
        (fun e : Cell K × Cell K => Routes.dist e.1 e.2 ≤ R) := by
    ext e
    rcases e with ⟨x,y⟩
    simp
  rw [← heq]
  exact (List.toFinset_card_of_nodup ((hP.product hQ).filter _)).symm

theorem output_nodup_of_componentLocal {K : ℕ} {P : List (Cell K)}
    {r : Set (Cell K) → Option (List (Cell K))} (hr : componentLocal P r)
    (B : Set (Cell K)) : (r B).toList.flatten.Nodup := by
  cases h : r B with
  | none => simp
  | some γ => simpa using (hr.1 B γ h).2.1

theorem StabilityChargeAssemblyStatement_holds :
    SFLean.Full.Routes.StabilityChargeAssemblyStatement := by
  intro hnom hnew hcharge K P Q r s R Rc hctx V B₁ B₂ hB₁ hB₂
  have hloc := hnew K P Q r s R Rc hctx V B₁ B₂ hB₁ hB₂
  obtain ⟨hK, _, _, _, _, hr, hs, _⟩ := hctx
  let γ := (r B₁).toList.flatten
  let γ' := (s B₂).toList.flatten
  have hγ : γ.Nodup := output_nodup_of_componentLocal hr B₁
  have hγ' : γ'.Nodup := output_nodup_of_componentLocal hs B₂
  let pairs := (γ.toFinset ×ˢ γ'.toFinset).filter
    (fun e : Cell K × Cell K => Routes.dist e.1 e.2 ≤ R)
  let nominal := ((γ.toFinset ∩ P.toFinset) ×ˢ (γ'.toFinset ∩ Q.toFinset)).filter
    (fun e : Cell K × Cell K => Routes.dist e.1 e.2 ≤ R)
  let shellPairs := (γ.toFinset ×ˢ γ'.toFinset).filter
    (fun e : Cell K × Cell K => Routes.dist e.1 e.2 ≤ R ∧
      (e.1 ∈ near 1 (shared Rc V P Q : Set (Cell K)) ∨
        e.2 ∈ near 1 (shared Rc V P Q : Set (Cell K))))
  have hsub : pairs ⊆ nominal ∪ shellPairs := by
    intro e he
    rcases e with ⟨x,y⟩
    obtain ⟨hxy, hd⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    by_cases hxp : x ∈ cells P
    · by_cases hyq : y ∈ cells Q
      · apply Finset.mem_union.mpr
        left
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_inter.mpr ⟨hx, List.mem_toFinset.mpr hxp⟩,
              Finset.mem_inter.mpr ⟨hy, List.mem_toFinset.mpr hyq⟩⟩, hd⟩
      · apply Finset.mem_union.mpr
        right
        have hl := hloc x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hd
        exact Finset.mem_filter.mpr ⟨hxy, hd, Or.inr (hl.2 hyq)⟩
    · apply Finset.mem_union.mpr
      right
      have hl := hloc x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hd
      exact Finset.mem_filter.mpr ⟨hxy, hd, Or.inl (hl.1 hxp)⟩
  have hn : nominal.card ≤ encounter R P Q := hnom K R P Q γ γ' hγ hγ'
  have hc : shellPairs.card ≤ 54*(2*R+1)^3 * overlap Rc V P Q :=
    hcharge K hK R (shared Rc V P Q) γ γ' hγ hγ'
  calc
    encounter R γ γ' = pairs.card := encounter_eq_pair_card R γ γ' hγ hγ'
    _ ≤ (nominal ∪ shellPairs).card := Finset.card_le_card hsub
    _ ≤ nominal.card + shellPairs.card := Finset.card_union_le _ _
    _ ≤ encounter R P Q + 54*(2*R+1)^3 * overlap Rc V P Q := Nat.add_le_add hn hc

end SFLean.Full.W.RTW107
