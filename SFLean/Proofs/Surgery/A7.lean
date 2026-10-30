module

public import SFLean.Proofs.Surgery.A7_Powerset

@[expose] public section

/-!
Lemma 7.12 (`lem:surgery-labels`), shared-cell summation and (7.18).
The powerset expansion includes the empty subset and empty labeling types.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
namespace A7
variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {RM : RouteMap G Skel}

theorem accepted_count (h5 : H5a D RM) {a : Grp} {σ : I ≃ J} {Γ : Skel} {γ : Route G}
    (hroute : RM.route (bad D a σ) Γ = some γ) :
    ∀ v ∈ γ.cells, D.mstar ≤ count D a σ v := by
  intro v hv
  have hs : bad D a σ ⊆ D.Λact := by intro w hw; exact (mem_filter.1 hw).1
  have ha := h5 _ hs Γ γ hroute v hv
  by_contra hn
  exact ha.2 (mem_filter.2 ⟨ha.1, Nat.lt_of_not_ge hn⟩)

theorem outgoing_sum (hN : RateNormalizationStatement G D) (hD : RowLaws D) (h5 : H5a D RM)
    (a : Grp) (γ γ' : Route G) (σ : I ≃ J) (Γ Γ' : Skel) :
    (∑ ℓ : Labeling D γ a, ∑ ℓ' : Labeling D γ' a, termOO D RM ℓ ℓ' σ Γ Γ') =
      if ∃ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a), indicatorOO D RM ℓ ℓ' σ Γ Γ'
      then 1 else 0 := by
  by_cases hr : RM.route (bad D a σ) Γ = some γ ∧ RM.route (bad D a σ) Γ' = some γ'
  · have hp : 0 < D.mstar := by have := hD.1; omega
    have hn1 (k : Fin γ.cells.length) : 0 < count D a σ γ.cells[k] :=
      hp.trans_le (accepted_count h5 hr.1 _ (List.getElem_mem _))
    have hn2 (k : Fin γ'.cells.length) : 0 < count D a σ γ'.cells[k] :=
      hp.trans_le (accepted_count h5 hr.2 _ (List.getElem_mem _))
    have hsum1 : (∑ ℓ : Labeling D γ a, (rate ℓ σ : ℝ)) = 1 := by
      exact_mod_cast hN γ a σ hn1
    have hsum2 : (∑ ℓ' : Labeling D γ' a, (rate ℓ' σ : ℝ)) = 1 := by
      exact_mod_cast hN γ' a σ hn2
    obtain ⟨ℓ, _, _⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hsum1]; norm_num :
      (∑ ℓ : Labeling D γ a, (rate ℓ σ : ℝ)) ≠ 0)
    obtain ⟨ℓ', _, _⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hsum2]; norm_num :
      (∑ ℓ' : Labeling D γ' a, (rate ℓ' σ : ℝ)) ≠ 0)
    have hex : ∃ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a), indicatorOO D RM ℓ ℓ' σ Γ Γ' :=
      ⟨ℓ, ℓ', hr⟩
    rw [ite_eq_left hex]
    simp only [termOO, indicatorOO, hr, true_and, ite_true]
    rw [← sum_mul_sum, hsum1, hsum2, one_mul]
  · have hi (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) :
        ¬ indicatorOO D RM ℓ ℓ' σ Γ Γ' := hr
    simp [termOO, hi]

theorem incoming_sum (hT : RelaxedTestsStatement G D RM) (hS : ScalarEstimatesStatement)
    (hG : GeomLaws G) (hD : RowLaws D) (h5 : H5a D RM)
    (R : ℕ) (Gcost lam η : ℝ) (hR : 1 ≤ R) (hGc : 1 ≤ Gcost) (hl : 1 ≤ lam)
    (hη : 0 ≤ η) (hη' : η ≤ 1/2) (hM : (D.M : ℝ) ≤ lam * D.mstar)
    (a : Grp) (γ γ' : Route G) (σ : I ≃ J) (Γ Γ' : Skel) :
    (∑ ℓ : Labeling D γ a, ∑ ℓ' : Labeling D γ' a,
      termII D RM R Gcost η ℓ ℓ' σ Γ Γ') ≤
      if ∃ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a), indicatorII D RM ℓ ℓ' σ Γ Γ'
      then Real.exp (epsilon D.mstar Gcost lam η * JR R (some γ) (some γ')) else 0 := by
  by_cases hi : ∃ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a), indicatorII D RM ℓ ℓ' σ Γ Γ'
  · rw [ite_eq_left hi]
    obtain ⟨hn, hb⟩ := hT hG hD h5 R Gcost lam η hR hGc hl hη hη' hM a γ γ' σ Γ Γ' hi
    let n := JR R (some γ) (some γ')
    let x := 8 * Gcost * lam ^ 2 / (D.mstar : ℝ)
    have hGc0 : 0 ≤ Gcost := le_trans zero_le_one hGc
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hF : 0 ≤ encounterLoss η n := by
      have hbase : 0 ≤ 1 - η := by linarith
      exact inv_nonneg.2 (pow_nonneg hbase _)
    have hpower : (1 + x) ^ (commonIndices γ γ').card ≤ Real.exp (x * n) := by
      exact (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + x) (common_card_le hG R γ γ')).trans
        (hS.2.2.1 x n hx)
    calc
      _ ≤ encounterLoss η n * Real.exp (3 * (n : ℝ) / D.mstar) *
          (∑ ℓ : Labeling D γ a, ∑ ℓ' : Labeling D γ' a,
            Gcost ^ (sharedCells D ℓ ℓ').card * relaxedFirst D ℓ ℓ' σ * relaxedSecond D ℓ ℓ' σ) := by
        rw [mul_sum]
        apply sum_le_sum
        intro ℓ _
        rw [mul_sum]
        apply sum_le_sum
        intro ℓ' _
        convert hb ℓ ℓ' using 1 <;> dsimp [n] <;> ring
      _ ≤ encounterLoss η n * Real.exp (3 * (n : ℝ) / D.mstar) *
          (1 + x) ^ (commonIndices γ γ').card :=
        mul_le_mul_of_nonneg_left (sum_weight_le hD Gcost lam hGc0 hl hM σ hn)
          (mul_nonneg hF (Real.exp_pos _).le)
      _ ≤ Real.exp (8 * η * n) * Real.exp (3 * (n : ℝ) / D.mstar) * Real.exp (x * n) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hS.1 η n hη hη') (Real.exp_pos _).le)
          hpower (pow_nonneg (by linarith) _) (by positivity)
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [epsilon, C1, x, n]
        ring
  · have hzero (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) :
        ¬ indicatorII D RM ℓ ℓ' σ Γ Γ' := fun h => hi ⟨ℓ, ℓ', h⟩
    simp [termII, hi, hzero]

end A7

variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]

/-- Lemma 7.12: the shared-cell estimates and the printed positive-term bound. -/
theorem node_a7 (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) :
    NodeA7Statement G D RM := by
  intro hT hN hS
  have hshared : SharedCellSumStatement G D RM := by
    intro hG hD h5 R Gcost lam η hR hGc hl hη hη' hM a γ γ' σ Γ Γ'
    exact ⟨A7.incoming_sum hT hS hG hD h5 R Gcost lam η hR hGc hl hη hη' hM a γ γ' σ Γ Γ',
      A7.outgoing_sum hN hD h5 a γ γ' σ Γ Γ'⟩
  refine ⟨hshared, ?_⟩
  intro hG hD h5 R Gcost lam η hR hGc hl hη hη' hM a γ γ' σ Γ Γ'
  obtain ⟨hii, hoo⟩ := hshared hG hD h5 R Gcost lam η hR hGc hl hη hη' hM a γ γ' σ Γ Γ'
  have hGc0 : 0 ≤ Gcost := le_trans zero_le_one hGc
  have hε : 0 ≤ epsilon D.mstar Gcost lam η := by unfold epsilon C1; positivity
  have he : 1 ≤ Real.exp (epsilon D.mstar Gcost lam η * JR R (some γ) (some γ')) := by
    exact Real.one_le_exp (mul_nonneg hε (Nat.cast_nonneg _))
  simp_rw [sum_add_distrib]
  rw [hoo]
  by_cases hi : ∃ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a), indicatorII D RM ℓ ℓ' σ Γ Γ'
  · by_cases ho : ∃ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a), indicatorOO D RM ℓ ℓ' σ Γ Γ'
    · simp only [hi, ho, ite_true, true_or, mul_one] at hii ⊢
      linarith
    · simp only [hi, ho, ite_true, ite_false, true_or, mul_one, add_zero] at hii ⊢
      linarith [Real.exp_pos (epsilon D.mstar Gcost lam η * JR R (some γ) (some γ'))]
  · by_cases ho : ∃ (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a), indicatorOO D RM ℓ ℓ' σ Γ Γ'
    · simp only [hi, ho, ite_false, ite_true, false_or, mul_one] at hii ⊢
      linarith
    · simp only [hi, ho, ite_false, false_or, mul_zero, add_zero] at hii ⊢
      exact hii

end SFLean.Surgery
