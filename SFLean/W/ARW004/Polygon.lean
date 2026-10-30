module

public import SFLean.Full.Area.AlgebraNodes
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Finite polygon reference, concatenation, similarity, and reversal identities. -/
noncomputable section
open scoped BigOperators

namespace SFLean.Full.W.ARW004

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem cross3_reference_edge (P Q a b : R3) :
    cross3 (P-b) (Q-P) = cross3 (P-a) (Q-P) +
      (cross3 (a-b) Q - cross3 (a-b) P) := by
  ext i
  fin_cases i <;>
    simp [cross3, crossProduct, PiLp.add_apply, PiLp.sub_apply] <;> ring

theorem cross3_sub_right (u v w : R3) :
    cross3 u (v-w) = cross3 u v - cross3 u w := by
  ext i
  fin_cases i <;>
    simp [cross3, crossProduct, PiLp.sub_apply] <;> ring

theorem cross3_similarity_edge (P Q a z : R3) (c : ℝ) :
    cross3 (c • P+z-(c • a+z)) (c • Q+z-(c • P+z)) =
      c^2 • cross3 (P-a) (Q-P) := by
  ext i
  fin_cases i <;>
    simp [cross3, crossProduct, PiLp.smul_apply] <;> ring

theorem cross3_reversal_edge (P Q a : R3) :
    cross3 (Q-a) (P-Q) = -cross3 (P-a) (Q-P) := by
  ext i
  fin_cases i <;>
    simp [cross3, crossProduct, PiLp.neg_apply] <;> ring

theorem fin_sum_telescope {G : Type*} [AddCommGroup G] (n : ℕ)
    (f : Fin (n+1) → G) :
    (∑ k : Fin n, (f k.succ - f k.castSucc)) = f (Fin.last n)-f 0 := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  apply (sub_eq_sub_iff_add_eq_add).2
  simpa only [add_comm] using h

theorem PolygonReferenceStatement_holds : SFLean.Full.Area.PolygonReferenceStatement := by
  intro n v a b
  calc
    polygonSum v b = (1/2 : ℝ) • ∑ k : Fin n,
        (cross3 (v k.castSucc-a) (v k.succ-v k.castSucc) +
          (cross3 (a-b) (v k.succ) - cross3 (a-b) (v k.castSucc))) := by
      unfold polygonSum
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      exact cross3_reference_edge _ _ a b
    _ = polygonSum v a +
        (1/2 : ℝ) • cross3 (a-b) (v (Fin.last n)-v 0) := by
      rw [Finset.sum_add_distrib,
        fin_sum_telescope n (fun k => cross3 (a-b) (v k)),
        ← cross3_sub_right, smul_add]
      rfl

theorem PolygonConcatenationStatement_holds :
    SFLean.Full.Area.PolygonConcatenationStatement := by
  intro n m v a
  unfold polygonSum
  rw [Fin.sum_univ_add, smul_add]
  rfl

theorem PolygonSimilarityStatement_holds : SFLean.Full.Area.PolygonSimilarityStatement := by
  intro n v a z c
  unfold polygonSum
  simp_rw [cross3_similarity_edge]
  rw [← Finset.smul_sum, smul_comm]

theorem PolygonReversalStatement_holds : SFLean.Full.Area.PolygonReversalStatement := by
  intro n v a
  unfold polygonSum
  simp only [Fin.rev_castSucc, Fin.rev_succ]
  calc
    _ = (1/2 : ℝ) • ∑ k : Fin n,
        -cross3 (v k.rev.castSucc-a) (v k.rev.succ-v k.rev.castSucc) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      exact cross3_reversal_edge _ _ a
    _ = _ := by
      rw [Finset.sum_neg_distrib, smul_neg]
      congr 2
      exact Equiv.sum_comp Fin.revPerm (fun k : Fin n =>
        cross3 (v k.castSucc-a) (v k.succ-v k.castSucc))

end SFLean.Full.W.ARW004
