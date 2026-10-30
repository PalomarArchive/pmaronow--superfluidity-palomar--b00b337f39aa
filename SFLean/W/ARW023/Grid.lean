module

public import SFLean.Full.Area.AlgebraProofs
public import SFLean.Full.Area.PartitionNodes
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.ARW023
open SFLean.Full.Defs.Paths SFLean.Full.Area

def cutGrid {n : ℕ} (p : Fin (n+1) → Time) (m : ℕ) : Fin (n*2^m+1) → Time :=
  Fin.lastCases (p (Fin.last n)) (fun i : Fin (n*2^m) =>
    segmentTime (p i.divNat.castSucc) (p i.divNat.succ) (meshTime m i.modNat.val))

theorem segmentTime_zero (u v : Time) : segmentTime u v zeroTime = u := by
  apply Subtype.ext
  simp [segmentTime, zeroTime]

theorem segmentTime_one (u v : Time) : segmentTime u v oneTime = v := by
  apply Subtype.ext
  simp [segmentTime, oneTime]

theorem meshTime_value (m j : ℕ) (hj : j ≤ 2^m) :
    (meshTime m j).val = (j : ℝ)/(2:ℝ)^m := by
  have hr : (j : ℝ) ≤ (2:ℝ)^m := by exact_mod_cast hj
  exact min_eq_right ((div_le_one (by positivity)).2 hr)

theorem cutGrid_castSucc {n : ℕ} (p : Fin (n+1) → Time) (m : ℕ)
    (k : Fin n) (j : Fin (2^m)) :
    cutGrid p m (finProdFinEquiv (k,j)).castSucc =
      segmentTime (p k.castSucc) (p k.succ) (meshTime m j.val) := by
  have hd : (finProdFinEquiv (k,j)).divNat = k :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (k,j))
  have hm : (finProdFinEquiv (k,j)).modNat = j :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k,j))
  simp only [cutGrid, Fin.lastCases_castSucc, hd, hm]

def cutIndex {n : ℕ} (m : ℕ) (k : Fin n) (j : Fin (2^m+1)) : Fin (n*2^m+1) :=
  ⟨j.val+2^m*k.val, by
    have hj := j.is_le
    have hk := Nat.mul_le_mul_left (2^m) (Nat.succ_le_of_lt k.is_lt)
    nlinarith⟩

theorem cutGrid_boundary {n : ℕ} (p : Fin (n+1) → Time) (m : ℕ) (k : Fin n) :
    cutGrid p m (cutIndex m k (Fin.last (2^m))) = p k.succ := by
  have hr : 0 < 2^m := by positivity
  by_cases hk : k.val+1 < n
  · let l : Fin n := ⟨k.val+1,hk⟩
    let z : Fin (2^m) := ⟨0,hr⟩
    have heq : cutIndex m k (Fin.last (2^m)) = (finProdFinEquiv (l,z)).castSucc := by
      apply Fin.ext
      simp [cutIndex, finProdFinEquiv, l, z]
      ring
    rw [heq, cutGrid_castSucc, show z.val = 0 from rfl, (mesh_endpoints m).1,
      segmentTime_zero]
    rfl
  · have heq : k.val+1 = n := by omega
    have hi : cutIndex m k (Fin.last (2^m)) = Fin.last (n*2^m) := by
      apply Fin.ext
      simp [cutIndex]
      nlinarith
    rw [hi]
    simp only [cutGrid, Fin.lastCases_last]
    congr 1
    apply Fin.ext
    exact heq.symm

theorem cutGrid_vertex {n : ℕ} (p : Fin (n+1) → Time) (m : ℕ)
    (k : Fin n) (j : Fin (2^m+1)) :
    cutGrid p m (cutIndex m k j) =
      segmentTime (p k.castSucc) (p k.succ) (meshTime m j.val) := by
  by_cases hj : j.val < 2^m
  · let l : Fin (2^m) := ⟨j.val,hj⟩
    have heq : cutIndex m k j = (finProdFinEquiv (k,l)).castSucc := by
      apply Fin.ext
      rfl
    rw [heq, cutGrid_castSucc]
  · have hjlast : j = Fin.last (2^m) := Fin.ext (by simp; omega)
    subst j
    rw [cutGrid_boundary, Fin.val_last, (mesh_endpoints m).2, segmentTime_one]

theorem cutGrid_succ {n : ℕ} (p : Fin (n+1) → Time) (m : ℕ)
    (k : Fin n) (j : Fin (2^m)) :
    cutGrid p m (finProdFinEquiv (k,j)).succ =
      segmentTime (p k.castSucc) (p k.succ) (meshTime m (j.val+1)) := by
  have heq : (finProdFinEquiv (k,j)).succ = cutIndex m k j.succ := by
    apply Fin.ext
    simp [cutIndex, finProdFinEquiv]
    omega
  rw [heq, cutGrid_vertex]
  rfl

theorem validPartition_pos {n : ℕ} {p : Fin (n+1) → Time} (hp : validPartition p) :
    0 < n := by
  by_contra hn
  have hn : n = 0 := by omega
  subst n
  have h : zeroTime = oneTime := hp.1.symm.trans hp.2.1
  have hv := congrArg Subtype.val h
  norm_num [zeroTime, oneTime] at hv

theorem cutGrid_step {n : ℕ} (p : Fin (n+1) → Time) (m : ℕ)
    (k : Fin n) (j : Fin (2^m)) :
    (cutGrid p m (finProdFinEquiv (k,j)).succ).val -
      (cutGrid p m (finProdFinEquiv (k,j)).castSucc).val =
      ((p k.succ).val-(p k.castSucc).val)/(2:ℝ)^m := by
  rw [cutGrid_succ, cutGrid_castSucc]
  change (1-(meshTime m (j.val+1)).val)*(p k.castSucc).val +
      (meshTime m (j.val+1)).val*(p k.succ).val -
    ((1-(meshTime m j.val).val)*(p k.castSucc).val +
      (meshTime m j.val).val*(p k.succ).val) = _
  rw [meshTime_value m (j.val+1) j.is_lt, meshTime_value m j.val j.is_lt.le]
  push_cast
  ring

theorem cutGrid_valid {n : ℕ} {p : Fin (n+1) → Time} (hp : validPartition p) (m : ℕ) :
    validPartition (cutGrid p m) := by
  have hn := validPartition_pos hp
  have hr : 0 < 2^m := by positivity
  refine ⟨?_, ?_, Fin.strictMono_iff_lt_succ.2 ?_⟩
  · let k : Fin n := ⟨0,hn⟩
    let j : Fin (2^m) := ⟨0,hr⟩
    have h0 : (finProdFinEquiv (k,j)).castSucc = 0 := Fin.ext rfl
    rw [← h0, cutGrid_castSucc, show j.val = 0 from rfl, (mesh_endpoints m).1,
      segmentTime_zero]
    exact hp.1
  · simpa only [cutGrid, Fin.lastCases_last] using hp.2.1
  · intro i
    obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    change (cutGrid p m (finProdFinEquiv (k,j)).castSucc).val <
      (cutGrid p m (finProdFinEquiv (k,j)).succ).val
    apply sub_pos.mp
    rw [cutGrid_step]
    apply div_pos _ (by positivity)
    exact sub_pos.mpr (hp.2.2 Fin.castSucc_lt_succ)

theorem cutGrid_mesh {n : ℕ} {p : Fin (n+1) → Time} (hp : validPartition p) (m : ℕ) :
    0 ≤ partitionMesh (cutGrid p m) ∧ partitionMesh (cutGrid p m) ≤ (1/2:ℝ)^m := by
  have hn := validPartition_pos hp
  have hr : 0 < 2^m := by positivity
  have hnr : 0 < n*2^m := Nat.mul_pos hn hr
  have hbound (i : Fin (n*2^m)) :
      (cutGrid p m i.succ).val - (cutGrid p m i.castSucc).val ≤ (1/2:ℝ)^m := by
    obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    rw [cutGrid_step, div_pow]
    have hl : (p k.succ).val - (p k.castSucc).val ≤ 1 := by
      linarith [(p k.succ).property.2, (p k.castSucc).property.1]
    simpa using div_le_div_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 2^m)
  have hb : BddAbove (Set.range (fun i : Fin (n*2^m) =>
      (cutGrid p m i.succ).val - (cutGrid p m i.castSucc).val)) :=
    ⟨(1/2:ℝ)^m, by rintro _ ⟨i,rfl⟩; exact hbound i⟩
  let i : Fin (n*2^m) := ⟨0,hnr⟩
  refine ⟨?_, csSup_le ⟨_,i,rfl⟩ ?_⟩
  · have hs := (cutGrid_valid hp m).2.2 (Fin.castSucc_lt_succ (i := i))
    change (cutGrid p m i.castSucc).val < (cutGrid p m i.succ).val at hs
    exact (sub_nonneg.mpr hs.le).trans (le_csSup hb ⟨i,rfl⟩)
  · rintro _ ⟨j,rfl⟩
    exact hbound j

theorem cutGrid_mesh_tendsto {n : ℕ} {p : Fin (n+1) → Time} (hp : validPartition p) :
    Tendsto (fun m => partitionMesh (cutGrid p m)) atTop (𝓝 0) := by
  apply squeeze_zero (fun m => (cutGrid_mesh hp m).1) (fun m => (cutGrid_mesh hp m).2)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem cutGrid_sum {n : ℕ} (p : Fin (n+1) → Time) (m : ℕ) (a : R3) (w : Path) :
    partitionSum (cutGrid p m) a w =
      ∑ k : Fin n, singleLeftSum m a (Area.segment (p k.castSucc) (p k.succ) w) := by
  classical
  unfold partitionSum polygonSum
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Fintype.sum_prod_type, cutGrid_castSucc, cutGrid_succ]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [dyadic_polygon]
  rfl

end SFLean.Full.W.ARW023
