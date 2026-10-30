module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 7.14, Step 4: exact cancellation at zero encounters

This is writer A's boundary case: split the component count first, and
use the separated-route identities when the skeleton encounter count vanishes.
-/
noncomputable section
open Finset
open scoped Classical
namespace SFLean.Surgery.A10
variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {RM : RouteMap G Skel}

lemma separated_signed_zero (hgeom : GeomLaws G) (hexact : ExactCombinatorialStatement G D)
    {R : ℕ} (hR : 1 ≤ R) (Gcost η : ℝ) (a : Grp)
    (p q : LabeledRoute G D a) (σ : I ≃ J) (Γ Γ' : Skel)
    (hJ : JR R (some p.1.toRoute) (some q.1.toRoute) = 0)
    (hi : indicatorII D RM p.2 q.2 σ Γ Γ' ↔ indicatorOO D RM p.2 q.2 σ Γ Γ')
    (hio : indicatorIO D RM p.2 q.2 σ Γ Γ' ↔ indicatorOO D RM p.2 q.2 σ Γ Γ')
    (hoi : indicatorOI D RM p.2 q.2 σ Γ Γ' ↔ indicatorOO D RM p.2 q.2 σ Γ Γ') :
    termII D RM R Gcost η p.2 q.2 σ Γ Γ' - termIO D RM p.2 q.2 σ Γ Γ' -
      termOI D RM p.2 q.2 σ Γ Γ' + termOO D RM p.2 q.2 σ Γ Γ' = 0 := by
  obtain ⟨hd, _, hconj, hinv⟩ := hexact hgeom R hR a a p q hJ
  have hint : p.2.selected ∩ q.2.selected = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd
  change conjugate p.2.perm q.2.perm = p.2.perm at hconj
  have h₁ : rate p.2 (ract σ q.2.perm) = rate p.2 σ := (hinv σ).1
  have h₂ : rate q.2 (ract σ p.2.perm) = rate q.2 σ := (hinv σ).2
  simp only [termII, termIO, termOI, termOO, hi, hio, hoi]
  split_ifs
  · simp only [hint, Finset.card_empty, pow_zero, hJ, encounterLoss,
      mul_zero, pow_zero, inv_one, mul_one, one_mul, hconj, h₁, h₂]
    ring
  · ring

lemma sigma_zero (hgeom : GeomLaws G) (hexact : ExactCombinatorialStatement G D)
    (hstable : IndicatorStabilityStatement G D RM) {R Rc : ℕ} (hR : 1 ≤ R)
    (Gcost η Cch : ℝ) (a : Grp) (σ : I ≃ J) (Γ Γ' : Skel)
    (hc : H5c RM R Rc Cch Γ Γ' (vuln D a σ) (bad D a σ))
    (hA : Astar RM Rc (vuln D a σ) Γ Γ' = 0)
    (hJ₀ : encounter G R (RM.skelCells Γ) (RM.skelCells Γ') = 0)
    (γ γ' : ActiveRoute G D) :
    routeSigma D RM R Gcost η a γ.toRoute γ'.toRoute σ Γ Γ' = 0 := by
  unfold routeSigma
  apply Finset.sum_eq_zero
  intro ℓ _
  apply Finset.sum_eq_zero
  intro ℓ' _
  have hs := (hstable hgeom R Rc Cch a σ Γ Γ' hc ⟨γ, ℓ⟩ ⟨γ', ℓ'⟩).2 hA
  by_cases ho : indicatorOO D RM ℓ ℓ' σ Γ Γ'
  · have hB : bad D a σ ⊆ vuln D a σ := by
      intro v hv
      simp only [bad, Finset.mem_filter] at hv
      simp only [vuln, Finset.mem_filter]
      exact ⟨hv.1, by omega⟩
    have he := hc.2.2 (bad D a σ) (bad D a σ) hB hB
    rw [ho.1, ho.2, hA, hJ₀] at he
    have hJ : JR R (some γ.toRoute) (some γ'.toRoute) = 0 := by
      norm_num at he
      exact he
    exact separated_signed_zero hgeom hexact hR Gcost η a ⟨γ, ℓ⟩ ⟨γ', ℓ'⟩ σ Γ Γ'
      hJ hs.1 hs.2.1 hs.2.2
  · have hi := not_congr hs.1
    have hio := not_congr hs.2.1
    have hoi := not_congr hs.2.2
    simp [termII, termIO, termOI, termOO, ho, hi.mpr ho, hio.mpr ho, hoi.mpr ho]

end SFLean.Surgery.A10
