module

public import SFLean.Full.Area.PartitionNodes
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.ARW019
open SFLean.Full.Defs.Paths SFLean.Full.Area

lemma validPartition_pos {n : ℕ} {p : Fin (n + 1) → Time}
    (hp : validPartition p) : 0 < n := by
  by_contra hn
  have hn : n = 0 := by omega
  subst n
  have h : zeroTime = oneTime := hp.1.symm.trans hp.2.1
  have := congrArg Subtype.val h
  norm_num [zeroTime, oneTime] at this

lemma refinement_embedding {n m : ℕ} {p : Fin (n + 1) → Time}
    {q : Fin (m + 1) → Time} (hp : validPartition p) (hq : validPartition q)
    (hpq : refines p q) :
    ∃ f : Fin (n + 1) → Fin (m + 1), StrictMono f ∧ f 0 = 0 ∧
      f (Fin.last n) = Fin.last m ∧ ∀ i, q (f i) = p i := by
  have hex (i : Fin (n + 1)) : ∃ j, q j = p i := hpq ⟨i, rfl⟩
  choose f hf using hex
  have hmono : StrictMono f := by
    intro i j hij
    apply hq.2.2.lt_iff_lt.mp
    rw [hf, hf]
    exact hp.2.2 hij
  refine ⟨f, hmono, ?_, ?_, hf⟩
  · apply hq.2.2.injective
    rw [hf, hp.1, hq.1]
  · apply hq.2.2.injective
    rw [hf, hp.2.1, hq.2.1]

lemma index_interval_exists {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1))
    (hzero : f 0 = 0) (hlast : f (Fin.last n) = Fin.last m) (k : Fin m) :
    ∃ i : Fin n, f i.castSucc ≤ k.castSucc ∧ k.succ ≤ f i.succ := by
  classical
  let S := Finset.univ.filter (fun i => f i ≤ k.castSucc)
  have hS : S.Nonempty := ⟨0, by simp [S, hzero]⟩
  let r := S.max' hS
  have hr : f r ≤ k.castSucc := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hrlt : r.val < n := by
    by_contra hn
    have he : r = Fin.last n := by
      apply Fin.ext
      change r.val = n
      have := r.isLt
      omega
    rw [he, hlast] at hr
    have hk := k.isLt
    change m ≤ k.val at hr
    omega
  let i : Fin n := ⟨r.val, hrlt⟩
  have hir : i.castSucc = r := Fin.ext rfl
  refine ⟨i, by simpa only [hir] using hr, ?_⟩
  by_contra hn
  have hle : f i.succ ≤ k.castSucc := by
    change (f i.succ).val ≤ k.val
    have hn : ¬ k.val + 1 ≤ (f i.succ).val := hn
    omega
  have hmem : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
  have hmax := Finset.le_max' S i.succ hmem
  change i.val + 1 ≤ r.val at hmax
  change r.val + 1 ≤ r.val at hmax
  omega

lemma index_interval_unique {n m : ℕ} {f : Fin (n + 1) → Fin (m + 1)}
    (hf : StrictMono f) {k : Fin m} {i j : Fin n}
    (hi : f i.castSucc ≤ k.castSucc ∧ k.succ ≤ f i.succ)
    (hj : f j.castSucc ≤ k.castSucc ∧ k.succ ≤ f j.succ) : i = j := by
  apply le_antisymm
  · by_contra h
    have hji : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      change ¬ i.val ≤ j.val at h
      omega
    have hh := hj.2.trans ((hf.monotone hji).trans hi.1)
    change k.val + 1 ≤ k.val at hh
    omega
  · by_contra h
    have hij : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      change ¬ j.val ≤ i.val at h
      omega
    have hh := hi.2.trans ((hf.monotone hij).trans hj.1)
    change k.val + 1 ≤ k.val at hh
    omega

lemma finite_telescope {E : Type*} [AddCommGroup E] {m : ℕ}
    (v : Fin (m + 1) → E) (i j : Fin (m + 1)) (hij : i ≤ j) :
    (∑ k : Fin m, if i ≤ k.castSucc ∧ k.succ ≤ j then v k.succ - v k.castSucc else 0) =
      v j - v i := by
  classical
  let V : ℕ → E := fun k => if h : k < m + 1 then v ⟨k, h⟩ else 0
  have hV (k : Fin (m + 1)) : V k.val = v k := by simp only [V, dite_eq_left k.isLt]
  have hstep (k : Fin m) : v k.succ - v k.castSucc = V (k.val + 1) - V k.val := by
    exact (congrArg₂ (· - ·) (hV k.succ) (hV k.castSucc)).symm
  calc
    _ = ∑ k : Fin m, if i.val ≤ k.val ∧ k.val < j.val then
        V (k.val + 1) - V k.val else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hstep]
      congr 1
    _ = ∑ k ∈ Finset.range m, if i.val ≤ k ∧ k < j.val then V (k + 1) - V k else 0 :=
      Fin.sum_univ_eq_sum_range
        (fun k => if i.val ≤ k ∧ k < j.val then V (k + 1) - V k else 0) m
    _ = ∑ k ∈ Finset.Ico i.val j.val, (V (k + 1) - V k) := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have hj := j.isLt
      omega
    _ = V j.val - V i.val := Finset.sum_Ico_sub V hij
    _ = _ := by rw [hV, hV]

lemma interval_le_mesh {n : ℕ} (p : Fin (n + 1) → Time) (i : Fin n) :
    (p i.succ).val - (p i.castSucc).val ≤ partitionMesh p := by
  apply le_csSup (Set.finite_range _).bddAbove
  exact ⟨i, rfl⟩

lemma partition_total_length {n : ℕ} {p : Fin (n + 1) → Time} (hp : validPartition p) :
    (∑ k : Fin n, ((p k.succ).val - (p k.castSucc).val)) = 1 := by
  have h := finite_telescope (fun i => (p i).val) 0 (Fin.last n) (Fin.zero_le _)
  simpa [Fin.le_last, hp.1, hp.2.1, zeroTime, oneTime] using h

def crossLeft (u : R3) : R3 →ₗ[ℝ] R3 :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
    ((crossProduct u).comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap)

lemma crossLeft_apply (u v : R3) : crossLeft u v = cross3 u v := rfl

lemma cross3_sub_left (u v z : R3) : cross3 (u - v) z = cross3 u z - cross3 v z := by
  ext c
  fin_cases c <;> simp [cross3, cross_apply]

lemma block_telescope {E : Type*} [AddCommGroup E] {n m : ℕ}
    (v : Fin (m + 1) → E) (f : Fin (n + 1) → Fin (m + 1)) (hf : StrictMono f)
    (g : Fin m → Fin n)
    (hg : ∀ k, f (g k).castSucc ≤ k.castSucc ∧ k.succ ≤ f (g k).succ)
    (i : Fin n) :
    (∑ k : Fin m, if g k = i then v k.succ - v k.castSucc else 0) =
      v (f i.succ) - v (f i.castSucc) := by
  classical
  have hiff (k : Fin m) : g k = i ↔ f i.castSucc ≤ k.castSucc ∧ k.succ ≤ f i.succ :=
    ⟨fun h => h ▸ hg k, fun h => index_interval_unique hf (hg k) h⟩
  simp_rw [hiff]
  exact finite_telescope v _ _ (hf.monotone (Fin.castSucc_le_succ i))

lemma polygon_refinement {n m : ℕ} (v : Fin (m + 1) → R3)
    (f : Fin (n + 1) → Fin (m + 1)) (hf : StrictMono f) (g : Fin m → Fin n)
    (hg : ∀ k, f (g k).castSucc ≤ k.castSucc ∧ k.succ ≤ f (g k).succ) :
    polygonSum v 0 - polygonSum (fun i => v (f i)) 0 =
      (1/2 : ℝ) • ∑ k : Fin m, cross3 (v k.castSucc - v (f (g k).castSucc))
        (v k.succ - v k.castSucc) := by
  classical
  have hcoarse :
      (∑ i : Fin n, cross3 (v (f i.castSucc)) (v (f i.succ) - v (f i.castSucc))) =
        ∑ k : Fin m, cross3 (v (f (g k).castSucc)) (v k.succ - v k.castSucc) := by
    calc
      _ = ∑ i : Fin n, crossLeft (v (f i.castSucc))
          (∑ k : Fin m, if g k = i then v k.succ - v k.castSucc else 0) := by
        simp_rw [block_telescope v f hf g hg, crossLeft_apply]
      _ = ∑ i : Fin n, ∑ k : Fin m,
          if g k = i then cross3 (v (f i.castSucc)) (v k.succ - v k.castSucc) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> simp [← crossLeft_apply]
      _ = _ := by rw [Finset.sum_comm]; simp
  unfold polygonSum
  simp only [sub_zero]
  rw [← smul_sub, hcoarse, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact (cross3_sub_left _ _ _).symm

lemma partition_refinement_decomposition {n m : ℕ} {p : Fin (n + 1) → Time}
    {q : Fin (m + 1) → Time} (hp : validPartition p) (hq : validPartition q)
    (hpq : refines p q) :
    ∃ g : Fin m → Fin n,
      (∀ k, p (g k).castSucc ≤ q k.castSucc ∧ q k.succ ≤ p (g k).succ) ∧
      ∀ w : Path, partitionSum q 0 w - partitionSum p 0 w =
        (1/2 : ℝ) • ∑ k : Fin m, cross3 (w (q k.castSucc) - w (p (g k).castSucc))
          (w (q k.succ) - w (q k.castSucc)) := by
  classical
  obtain ⟨f, hf, hf0, hflast, hfp⟩ := refinement_embedding hp hq hpq
  choose g hg using index_interval_exists f hf0 hflast
  refine ⟨g, ?_, ?_⟩
  · intro k
    have h₁ := hq.2.2.monotone (hg k).1
    have h₂ := hq.2.2.monotone (hg k).2
    rw [hfp] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · intro w
    simpa only [partitionSum, hfp] using polygon_refinement (fun i => w (q i)) f hf g hg

end SFLean.Full.W.ARW019
