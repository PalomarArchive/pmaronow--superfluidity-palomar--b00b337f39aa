module

public import SFLean.Proofs.Surgery.A6_Telescope
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Lemma 7.12, pointwise relaxed accessibility estimate.
The denominator telescope charges one changed row to each first-route encounter
and two changed rows to each second-route encounter.
-/
noncomputable section
open Finset
open scoped Classical
namespace SFLean.Surgery
variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]

namespace A6

theorem half_bound {m n n' : ℕ} (hm : 4 ≤ m) (hn : m ≤ n')
    (hd : |(n' : ℤ) - (n : ℤ)| ≤ 2) : (m : ℝ) / 2 ≤ n := by
  have hd' := (abs_le.mp hd).2
  have hmn : m ≤ n + 2 := by omega
  have hmn' : (m : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hmn
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem base_counts {G : CellGeom Cell} {D : RowData I J Cell Grp}
    {RM : RouteMap G Skel} (hF : LemSurgeryFieldsStatement G D)
    (hG : GeomLaws G) (hD : RowLaws D) (h5 : H5a D RM)
    {a : Grp} {γ γ' : Route G} {σ : I ≃ J} {Γ Γ' : Skel}
    (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a)
    (hi : indicatorII D RM ℓ ℓ' σ Γ Γ') :
    ∀ v ∈ γ.cells.toFinset ∪ γ'.cells.toFinset, (D.mstar : ℝ) / 2 ≤ count D a σ v := by
  have h₁ := accepted_counts RM h5 (ract σ ℓ'.perm) Γ hi.1
  have h₂ := accepted_counts RM h5 (ract σ (conjugate ℓ.perm ℓ'.perm)) Γ' hi.2
  have hf := field_counts hF hG (fun v hv => (h₁ v hv).1)
    (fun v hv => (h₂ v hv).1) ℓ ℓ' σ
  intro v hv
  rcases mem_union.1 hv with hv | hv
  · have hd := (hf.2 (ract σ ℓ'.perm) (by simp)).2.2.1 v
    exact half_bound hD.1 (h₁ v (List.mem_toFinset.1 hv)).2 hd
  · have hd := (hf.2 (ract σ (conjugate ℓ.perm ℓ'.perm)) (by simp)).2.2.1 v
    exact half_bound hD.1 (h₂ v (List.mem_toFinset.1 hv)).2 hd

end A6

theorem node_a6 (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) :
    NodeA6Statement G D RM := by
  intro hF hS hG hD h5 R Gcost lam η hR hGcost hlam hη hηhalf hM a γ γ' σ Γ Γ' hex
  obtain ⟨ℓ₀, ℓ'₀, h₀⟩ := hex
  have hbase := A6.base_counts hF hG hD h5 ℓ₀ ℓ'₀ h₀
  refine ⟨hbase, ?_⟩
  intro ℓ ℓ'
  have hm : 0 < D.mstar := by have := hD.1; omega
  have hmr : (0 : ℝ) < D.mstar := by exact_mod_cast hm
  have hpos₁ (k : Fin γ.cells.length) : 0 < count D a σ γ.cells[k] := by
    have hb := hbase γ.cells[k] (mem_union_left _ (List.mem_toFinset.2 (List.getElem_mem k.isLt)))
    have hr : (0 : ℝ) < count D a σ γ.cells[k] := lt_of_lt_of_le (by positivity) hb
    exact_mod_cast hr
  have hpos₂ (k : Fin γ'.cells.length) : 0 < count D a σ γ'.cells[k] := by
    have hb := hbase γ'.cells[k] (mem_union_right _ (List.mem_toFinset.2 (List.getElem_mem k.isLt)))
    have hr : (0 : ℝ) < count D a σ γ'.cells[k] := lt_of_lt_of_le (by positivity) hb
    exact_mod_cast hr
  have hgc : 0 ≤ Gcost := le_trans (by norm_num) hGcost
  have hloss : 0 ≤ encounterLoss η (JR R (some γ) (some γ')) := by
    have hη' : 0 ≤ 1 - η := by linarith
    unfold encounterLoss
    positivity
  by_cases hi : indicatorII D RM ℓ ℓ' σ Γ Γ'
  · have h₁ := A6.accepted_counts RM h5 (ract σ ℓ'.perm) Γ hi.1
    have h₂ := A6.accepted_counts RM h5 (ract σ (conjugate ℓ.perm ℓ'.perm)) Γ' hi.2
    have hf := A6.field_counts hF hG (fun v hv => (h₁ v hv).1)
      (fun v hv => (h₂ v hv).1) ℓ ℓ' σ
    have hb₁ := A6.denominator_telescope hS hm ℓ σ (ract σ ℓ'.perm)
      (fun k => A6.neighbors G R γ' γ.cells[k])
      (fun k => γ.cells[k] ∈ sharedCells D ℓ ℓ' ∨ D.A (ℓ k).1 (σ (ℓ k).1) = true)
      hpos₁ (fun k => (h₁ _ (List.getElem_mem k.isLt)).2)
      (fun k => A6.first_count_bound hG R ℓ' σ γ.cells[k]) (A6.first_test ℓ ℓ' σ)
    have hsum₁ : (∑ k : Fin γ.cells.length, (A6.neighbors G R γ' γ.cells[k] : ℝ)) =
        (JR R (some γ) (some γ') : ℝ) := by
      exact_mod_cast A6.sum_neighbors R γ γ'
    rw [hsum₁] at hb₁
    have hb₁' : (rate ℓ (ract σ ℓ'.perm) : ℝ) ≤
        Real.exp ((JR R (some γ) (some γ') : ℝ) / D.mstar) * relaxedFirst D ℓ ℓ' σ := by
      apply hb₁.trans_eq
      unfold relaxedFirst
      congr 1
      apply prod_congr rfl
      intro k hk
      split_ifs <;> rfl
    have hb₂ := A6.denominator_telescope hS hm ℓ' σ (ract σ (conjugate ℓ.perm ℓ'.perm))
      (fun k => 2 * A6.neighbors G R γ γ'.cells[k])
      (fun k => γ'.cells[k] ∈ sharedCells D ℓ ℓ' ∨
        γ'.cells[predecessor γ' k] ∈ sharedCells D ℓ ℓ' ∨ D.A (ℓ' k).1 (σ (ℓ' k).1) = true)
      hpos₂ (fun k => (h₂ _ (List.getElem_mem k.isLt)).2)
      (fun k => A6.second_count_bound hG hR ℓ ℓ' σ hf.1
        (hf.2 _ (by simp)).1 γ'.cells[k]) (A6.second_test ℓ ℓ' σ)
    have hsum₂ : (∑ k : Fin γ'.cells.length, ((2 * A6.neighbors G R γ γ'.cells[k] : ℕ) : ℝ)) =
        2 * (JR R (some γ) (some γ') : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, ← mul_sum]
      congr 1
      exact_mod_cast A6.sum_neighbors_reverse hG R γ γ'
    rw [hsum₂] at hb₂
    have hb₂' : (rate ℓ' (ract σ (conjugate ℓ.perm ℓ'.perm)) : ℝ) ≤
        Real.exp (2 * (JR R (some γ) (some γ') : ℝ) / D.mstar) * relaxedSecond D ℓ ℓ' σ := by
      apply hb₂.trans_eq
      unfold relaxedSecond
      congr 1
      apply prod_congr rfl
      intro k hk
      split_ifs <;> rfl
    have hp := mul_le_mul hb₁' hb₂'  (NNReal.coe_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (A6.relaxed_first_nonneg ℓ ℓ' σ))
    have hexp : Real.exp ((JR R (some γ) (some γ') : ℝ) / D.mstar) *
        Real.exp (2 * (JR R (some γ) (some γ') : ℝ) / D.mstar) =
        Real.exp (3 * (JR R (some γ) (some γ') : ℝ) / D.mstar) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [termII, if_pos hi, ← A6.shared_card ℓ ℓ']
    calc
      _ ≤ Gcost ^ (sharedCells D ℓ ℓ').card * encounterLoss η (JR R (some γ) (some γ')) *
          ((Real.exp ((JR R (some γ) (some γ') : ℝ) / D.mstar) * relaxedFirst D ℓ ℓ' σ) *
          (Real.exp (2 * (JR R (some γ) (some γ') : ℝ) / D.mstar) * relaxedSecond D ℓ ℓ' σ)) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp (mul_nonneg (pow_nonneg hgc _) hloss)
      _ = _ := by
        calc
          _ = Gcost ^ (sharedCells D ℓ ℓ').card * encounterLoss η (JR R (some γ) (some γ')) *
            (Real.exp ((JR R (some γ) (some γ') : ℝ) / D.mstar) *
            Real.exp (2 * (JR R (some γ) (some γ') : ℝ) / D.mstar)) *
            relaxedFirst D ℓ ℓ' σ * relaxedSecond D ℓ ℓ' σ := by ring
          _ = _ := by rw [hexp]
  · rw [termII, if_neg hi]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hgc _) hloss) (Real.exp_pos _).le)
      (A6.relaxed_first_nonneg ℓ ℓ' σ)) (A6.relaxed_second_nonneg ℓ ℓ' σ)

end SFLean.Surgery
