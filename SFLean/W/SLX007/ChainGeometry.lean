module

public import SFLean.W.SLX007.Chain
public import SFLean.W.SLX007.Parts
public import SFLean.W.SLW049.Joining

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.SLX007
open SFLean.Full.Defs.Paths SFLean.Full.Slabs
open SFLean.Full.W.SLW050

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def foldPieces (G : Gas N X) :
    {J : ℕ} → (Fin J → Duration) → (Fin J → Slab N X) → Slab N X
  | 0, _, _ => defaultSlab G
  | _+1, t, p => foldSlabs G t p

def chainTime {J : ℕ} (t : Fin J → Duration) (j : Fin J) (u : Time) : Time :=
  clampTime ((SFLean.Full.W.SLW008.cutTime (fun k => (t k).val) j.val +
    (t j).val * u.val) / ∑ k, (t k).val)

theorem chainTime_val {J : ℕ} (t : Fin J → Duration) (j : Fin J) (u : Time) :
    (chainTime t j u).val =
      (SFLean.Full.W.SLW008.cutTime (fun k => (t k).val) j.val +
        (t j).val * u.val) / ∑ k, (t k).val := by
  let d := fun k : Fin J => (t k).val
  have hd : ∀ k, 0 ≤ d k := fun k => (t k).property.le
  have hsum : 0 < ∑ k, d k := (t j).property.trans_le
    (Finset.single_le_sum (fun k _ => hd k) (Finset.mem_univ j))
  have ha := SFLean.Full.W.SLW008.cutTime_mono d hd (Nat.zero_le j.val)
  rw [SFLean.Full.W.SLW008.cutTime_zero] at ha
  have hb := SFLean.Full.W.SLW008.cutTime_mono d hd (Nat.succ_le_of_lt j.isLt)
  rw [SFLean.Full.W.SLW008.cutTime_succ, SFLean.Full.W.SLW008.cutTime_total] at hb
  change max 0 (min 1 _) = _
  rw [min_eq_right ((div_le_one hsum).2 (by
    have hm := mul_le_mul_of_nonneg_left u.property.2 (hd j)
    linarith)), max_eq_right
      (div_nonneg (add_nonneg ha (mul_nonneg (hd j) u.property.1)) hsum.le)]

theorem cutTime_tail {n : ℕ} (t : Fin (n+2) → Duration) (j : Fin (n+1)) :
    SFLean.Full.W.SLW008.cutTime (fun k => (t k).val) j.succ.val =
      (t 0).val + SFLean.Full.W.SLW008.cutTime (fun k => (t k.succ).val) j.val := by
  simp [SFLean.Full.W.SLW008.cutTime, Fin.sum_univ_succ]

theorem chainTime_first {n : ℕ} (t : Fin (n+2) → Duration) (u : Time) :
    chainTime t 0 u = prefixTime (t 0) (chainDuration (fun i => t i.succ)) u := by
  apply Subtype.ext
  rw [chainTime_val, Fin.sum_univ_succ,
    ← chainDuration_val (fun i : Fin (n+1) => t i.succ)]
  simp only [Fin.val_zero, SFLean.Full.W.SLW008.cutTime_zero, zero_add]
  change (t 0).val * u.val / ((t 0).val + (chainDuration (fun i => t i.succ)).val) = _
  exact (div_mul_eq_mul_div _ _ _).symm

theorem chainTime_succ {n : ℕ} (t : Fin (n+2) → Duration)
    (j : Fin (n+1)) (u : Time) :
    chainTime t j.succ u = suffixTime (t 0) (chainDuration (fun i => t i.succ))
      (chainTime (fun i => t i.succ) j u) := by
  apply Subtype.ext
  rw [chainTime_val, cutTime_tail, Fin.sum_univ_succ, ← chainDuration_val]
  change _ = ((t 0).val + (chainDuration (fun i => t i.succ)).val *
    (chainTime (fun i => t i.succ) j u).val) /
      ((t 0).val + (chainDuration (fun i => t i.succ)).val)
  rw [chainTime_val, ← chainDuration_val,
    mul_div_cancel₀ _ (chainDuration (fun i => t i.succ)).property.ne']
  congr 1
  ring

theorem chainTime_single (t : Fin 1 → Duration) (u : Time) : chainTime t 0 u = u := by
  apply Subtype.ext
  rw [chainTime_val]
  simp [SFLean.Full.W.SLW008.cutTime_zero, (t 0).property.ne']

theorem prefixPermutation_tail {n : ℕ} (p : Fin (n+2) → Slab N X)
    (m : ℕ) (hm : m ≤ n+1) :
    prefixPermutation p (m+1) =
      prefixPermutation (fun i : Fin (n+1) => p i.succ) m * codeEquiv (p 0).1 := by
  induction m with
  | zero => simp [prefixPermutation]
  | succ m ih =>
    rw [SFLean.Full.W.SLW008.prefixPermutation_succ p ⟨m+1, by omega⟩,
      SFLean.Full.W.SLW008.prefixPermutation_succ
        (fun i : Fin (n+1) => p i.succ) ⟨m, by omega⟩, ih (by omega)]
    simp only [mul_assoc]
    congr 3

theorem foldSlabs_code (G : Gas N X) {n : ℕ} (t : Fin (n+1) → Duration)
    (p : Fin (n+1) → Slab N X) :
    codeEquiv (foldSlabs G t p).1 = prefixPermutation p (n+1) := by
  induction n with
  | zero => simp [foldSlabs, prefixPermutation]
  | succ n ih =>
    rw [prefixPermutation_tail p (n+1) le_rfl, ← ih (fun i => t i.succ) (fun i => p i.succ)]
    ext i
    rfl

theorem foldSlabs_path_of_joins (G : Gas N X) {n : ℕ} (t : Fin (n+1) → Duration)
    (p : Fin (n+1) → Slab N X) (x : SlabPath N X)
    (hx : ∀ j u i, x (chainTime t j u) i = (p j).2 u (prefixPermutation p j.val i)) :
    (foldSlabs G t p).2 = x := by
  induction n generalizing x with
  | zero =>
    ext u i
    have hi := hx 0 u i
    simpa only [chainTime_single, prefixPermutation, Fin.val_zero, List.range_zero,
      List.foldl_nil, Equiv.Perm.one_apply, foldSlabs] using hi.symm
  | succ n ih =>
    let r : Fin (n+1) → Duration := fun i => t i.succ
    let q : Fin (n+1) → Slab N X := fun i => p i.succ
    let σ := codeEquiv (p 0).1
    let y : SlabPath N X :=
      ⟨fun u i => x (suffixTime (t 0) (chainDuration r) u) (σ.symm i), by
        unfold suffixTime
        fun_prop⟩
    have hy : ∀ j u i, y (chainTime r j u) i = (q j).2 u (prefixPermutation q j.val i) := by
      intro j u i
      change x (suffixTime (t 0) (chainDuration r) (chainTime r j u)) (σ.symm i) = _
      rw [← chainTime_succ t j u, hx]
      rw [show j.succ.val = j.val+1 from rfl, prefixPermutation_tail p j.val j.isLt.le]
      simp [Equiv.Perm.mul_apply, q, σ]
    have htail := ih r q y hy
    apply SFLean.Full.W.SLW049.binaryCat_path_eq_of_binaryJoins
    constructor
    · intro u
      funext i
      have hi := hx 0 u i
      rw [chainTime_first] at hi
      simpa only [prefixPermutation, Fin.val_zero, List.range_zero,
        List.foldl_nil, Equiv.Perm.one_apply] using hi
    · intro u i
      rw [htail]
      change x (suffixTime (t 0) (chainDuration r) u) i =
        x (suffixTime (t 0) (chainDuration r) u) (σ.symm (σ i))
      rw [Equiv.symm_apply_apply]

theorem foldPieces_code (G : Gas N X) {J : ℕ} (hJ : 0 < J)
    (t : Fin J → Duration) (p : Fin J → Slab N X) :
    codeEquiv (foldPieces G t p).1 = prefixPermutation p J := by
  cases J with
  | zero => omega
  | succ n => exact foldSlabs_code G t p

theorem foldPieces_path_of_joins (G : Gas N X) {J : ℕ} (hJ : 0 < J)
    (t : Fin J → Duration) (p : Fin J → Slab N X) (x : SlabPath N X)
    (hx : ∀ j u i, x (chainTime t j u) i = (p j).2 u (prefixPermutation p j.val i)) :
    (foldPieces G t p).2 = x := by
  cases J with
  | zero => omega
  | succ n => exact foldSlabs_path_of_joins G t p x hx

theorem foldPieces_eq_cat (G : Gas N X) (β δ : Duration) (hle : δ.val ≤ β.val)
    (w : Decomposed N X β δ) (hj : Joins β δ w.2 (catPath G β δ w)) :
    foldPieces G (slabDuration β δ) w.2 = Cat G β δ w := by
  have hn : 0 < slabCount β δ := by
    have := (schedule β δ hle).1
    unfold slabCount
    omega
  have htime (j : Fin (slabCount β δ)) (u : Time) :
      chainTime (slabDuration β δ) j u = globalTime β δ j u := by
    unfold chainTime globalTime
    rw [(schedule β δ hle).2.2.2.1]
    rfl
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun π : Equiv.Perm (Fin N) => (π : Fin N → Fin N))
      (foldPieces_code G hn _ _)
  · apply foldPieces_path_of_joins G hn
    intro j u i
    rw [htime]
    exact hj j u i

end SFLean.Full.W.SLX007
