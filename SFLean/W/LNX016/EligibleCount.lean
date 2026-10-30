module

public import SFLean.Full.NCRI.BridgeNodes

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.LNX016

open SFLean.Full.NCRI

theorem cell_dist_le_one (v : Cell) {y : R3} (hy : y ∈ cell v) :
    dist y (center v) ≤ 1 := by
  rw [EuclideanSpace.dist_eq]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by norm_num, ?_⟩
  have hcoord (j : Fin 3) : dist (y j) (center v j) ^ 2 ≤ (1/4 : ℝ) := by
    have hj := hy j
    change -1/2 ≤ y j - (v j : ℝ) ∧ y j - (v j : ℝ) < 1/2 at hj
    rw [Real.dist_eq, sq_abs]
    change (y j - (v j : ℝ))^2 ≤ (1/4 : ℝ)
    nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcoord j)
  norm_num at hs ⊢
  linarith

theorem path_dist_le_diameter (p : Path) (u : Time) :
    dist (p u) (p 0) ≤ diameter 0 1 p := by
  apply Metric.dist_le_diam_of_mem (isCompact_Icc.image p.continuous).isBounded
  · exact mem_image_of_mem p ⟨u.property.1, u.property.2⟩
  · exact mem_image_of_mem p ⟨le_rfl, zero_le_one⟩

theorem starter_visits {N : ℕ} (v : Cell) (x : ConfigurationPath N) (i : Fin N)
    (hi : i ∈ starters v (x 0)) : visits v i x := by
  classical
  have hy : x 0 i ∈ cell v := (Finset.mem_filter.mp hi).2
  exact ⟨0, (cell_dist_le_one v hy).trans (by norm_num)⟩

theorem eligible_of_not_discarded {N : ℕ} (s : Spatial) (D α t : ℝ)
    (v : Cell) (x : ConfigurationPath N)
    (hreg : ∀ i, visits v i x → regular s D α t (particle x i))
    (i : Fin N) (hy : x 0 i ∈ cell v)
    (hY : i ∉ closeLabels s D v (x 0))
    (hZ : i ∉ closeLabels s D v (x 1))
    (hshort : i ∉ longVisitors v x) : eligible s D α t v x i := by
  classical
  have hyc := cell_dist_le_one v hy
  have hv : visits v i x := ⟨0, by linarith⟩
  have hsmall : diameter 0 1 (particle x i) ≤ 1 := by
    by_contra! h
    exact hshort (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, h⟩)
  have hd (u : Time) : dist (x u i) (x 0 i) ≤ 1 :=
    (path_dist_le_diameter (particle x i) u).trans hsmall
  have hc (u : Time) : dist (x u i) (center v) ≤ 2 := by
    have hh := dist_triangle (x u i) (x 0 i) (center v)
    linarith [hd u]
  refine ⟨hy, (hc 1).trans (by norm_num), ?_, hreg i hv,
    fun u => (hc u).trans (by norm_num)⟩
  intro j hji
  constructor
  · by_contra! hh
    exact hY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, j, hji, hh⟩)
  · by_contra! hh
    exact hZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hc 1], j, hji, hh⟩)

theorem certificate_eligible_count {N : ℕ} (s : Spatial) (H D α t : ℝ)
    (v : Cell) (x : ConfigurationPath N) (h : certificate s H D α t v x) :
    (s.ell - 3*s.theta)*D ≤ ((eligibleLabels s D α t v x).card : ℝ) := by
  classical
  let E := eligibleLabels s D α t v x
  let A := closeLabels s D v (x 0)
  let B := closeLabels s D v (x 1)
  let T := longVisitors v x
  have hsub : starters v (x 0) ⊆ ((E ∪ A) ∪ B) ∪ T := by
    intro i hi
    by_cases he : i ∈ E
    · simp [he]
    by_cases ha : i ∈ A
    · simp [ha]
    by_cases hb : i ∈ B
    · simp [hb]
    by_cases ht : i ∈ T
    · simp [ht]
    exfalso
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      eligible_of_not_discarded s D α t v x h.2.2.2.2.1 i
        (Finset.mem_filter.mp hi).2 ha hb ht⟩)
  have hcard : (starters v (x 0)).card ≤ E.card + A.card + B.card + T.card := by
    apply (Finset.card_le_card hsub).trans
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
  have hc : ((starters v (x 0)).card : ℝ) ≤
      (E.card : ℝ) + (A.card : ℝ) + (B.card : ℝ) + (T.card : ℝ) := by
    exact_mod_cast hcard
  have h1 := h.1
  have h2 : (A.card : ℝ) < s.theta*D := h.2.1
  have h3 : (B.card : ℝ) < s.theta*D := h.2.2.1
  have h4 : (T.card : ℝ) < s.theta*D := h.2.2.2.2.2
  change _ ≤ (E.card : ℝ)
  nlinarith

theorem EligibleCountStatement_holds : SFLean.Full.NCRI.EligibleCountStatement := by
  classical
  intro s H D α t hs hD _ _ N v x hx
  constructor
  · have hsub : starters v (x 0) ⊆ visitors v x := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, starter_visits v x i hi⟩
    have hc : ((starters v (x 0)).card : ℝ) ≤ ((visitors v x).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hc.trans hx.2.2.2.1
  · have hgap : s.ell/2 ≤ s.ell - 3*s.theta := by linarith [hs.2.2.2.1]
    calc
      s.ell*D/2 = (s.ell/2)*D := by ring
      _ ≤ (s.ell - 3*s.theta)*D := mul_le_mul_of_nonneg_right hgap (by linarith)
      _ ≤ _ := certificate_eligible_count s H D α t v x hx

end SFLean.Full.W.LNX016
