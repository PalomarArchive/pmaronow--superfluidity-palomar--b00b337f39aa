module

public import SFLean.Full.Normal.GeometryNodes
public import Mathlib.MeasureTheory.OuterMeasure.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.NIX010
open SFLean.Full.Operators SFLean.Full.Normal

theorem exclusion_union_lt (hvolume : TorusVolumeStatement) (hball : BallVolumeStatement)
    (n : ℕ) (L : Length) (a : ℝ) (ha : 0 < a) (he : exclusion n L a < 1)
    (X : Configuration n L) :
    (singleLaw L) (⋃ i, {y | torusDistance L y (X i) < 3 * a}) <
      (singleLaw L) Set.univ := by
  classical
  have hv : 0 < L.val ^ 3 := pow_pos L.property _
  have hex : 36 * Real.pi * (n : ℝ) * a ^ 3 < L.val ^ 3 :=
    (div_lt_one hv).mp he
  calc
    (singleLaw L) (⋃ i, {y | torusDistance L y (X i) < 3 * a}) ≤
        ∑ i, (singleLaw L) {y | torusDistance L y (X i) < 3 * a} :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (36 * Real.pi * a ^ 3) :=
      Finset.sum_le_sum fun i _ => hball L a ha (X i)
    _ = ENNReal.ofReal (36 * Real.pi * (n : ℝ) * a ^ 3) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
      congr 1
      simp only [nsmul_eq_mul]
      ring
    _ < (singleLaw L) Set.univ := by
      rw [hvolume L]
      exact (ENNReal.ofReal_lt_ofReal_iff hv).mpr hex

theorem exists_clear_point (hvolume : TorusVolumeStatement) (hball : BallVolumeStatement)
    (n : ℕ) (L : Length) (a : ℝ) (ha : 0 < a) (he : exclusion n L a < 1)
    (X : Configuration n L) :
    ∃ y : Torus L, ∀ i, 3 * a ≤ torusDistance L y (X i) := by
  have hlt := exclusion_union_lt hvolume hball n L a ha he X
  by_contra! hn
  have hcover : (⋃ i, {y | torusDistance L y (X i) < 3 * a}) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨i, hi⟩ := hn y
    exact mem_iUnion.mpr ⟨i, hi⟩
  rw [hcover] at hlt
  exact (lt_irrefl _) hlt

theorem insert_allowed {n : ℕ} {L : Length} {a : ℝ} (ha : 0 < a)
    {X : Configuration n L} (hX : X ∈ torusAllowed n L a) {y : Torus L}
    (hy : ∀ i, 3 * a ≤ torusDistance L y (X i)) :
    insert X y ∈ torusAllowed (n + 1) L a := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro hij
    exact (hij rfl).elim
  · intro _
    change a < torusDistance L y (X j)
    linarith [hy j]
  · intro _
    change a < torusDistance L (X i) y
    have hsym : torusDistance L (X i) y = torusDistance L y (X i) := by
      simp only [torusDistance, dist_comm]
    rw [hsym]
    linarith [hy i]
  · intro hij
    exact hX i j (fun heq => hij (congrArg Fin.succ heq))

theorem InsertionDomainAssemblyStatement_holds :
    SFLean.Full.Normal.InsertionDomainAssemblyStatement := by
  intro hvolume hball n L a ha he hnonempty
  obtain ⟨X, hX⟩ := hnonempty
  obtain ⟨y, hy⟩ := exists_clear_point hvolume hball n L a ha he X
  exact ⟨insert X y, insert_allowed ha hX hy⟩

end SFLean.Full.W.NIX010
