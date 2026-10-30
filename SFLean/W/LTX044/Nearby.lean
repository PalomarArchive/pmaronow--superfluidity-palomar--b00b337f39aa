module

public import SFLean.Full.Torus.MassNodes
public import Mathlib.Data.Fintype.Pi

@[expose] public section

noncomputable section
open scoped BigOperators Classical
namespace SFLean.Full.W.LTX044
open SFLean.Full.Torus

def cyclicCode (K v w : ℕ) : ℤ :=
  if (w : ℤ) - v < -123 then (w : ℤ) - v + K + 123
  else if 123 < (w : ℤ) - v then (w : ℤ) - v - K + 123
  else (w : ℤ) - v + 123

theorem cyclicCode_bounds (K v w : ℕ) (hv : v < K) (hw : w < K)
    (h : min (Nat.dist v w) (K - Nat.dist v w) ≤ 123) :
    0 ≤ cyclicCode K v w ∧ cyclicCode K v w < 247 := by
  unfold cyclicCode
  by_cases hle : v ≤ w
  · rw [Nat.dist_eq_sub_of_le hle] at h
    split_ifs <;> omega
  · rw [Nat.dist_eq_sub_of_le_right (by omega)] at h
    split_ifs <;> omega

theorem cyclicCode_injective (K v w u : ℕ) (_hv : v < K) (hw : w < K)
    (hu : u < K) (_hK : 247 ≤ K)
    (h : cyclicCode K v w = cyclicCode K v u) : w = u := by
  unfold cyclicCode at h
  split_ifs at h <;> omega

theorem nearby_cells_card (p : SlabParams) (hK : 247 ≤ p.K.val) (v : Cell p) :
    (Finset.univ.filter (fun w => cellDist p v w ≤ 123)).card ≤ 247 ^ 3 := by
  let S := Finset.univ.filter (fun w => cellDist p v w ≤ 123)
  have hc (w : S) (c : Fin 3) :
      min (Nat.dist (v c).val (w.val c).val)
        (p.K.val - Nat.dist (v c).val (w.val c).val) ≤ 123 := by
    have hw := (Finset.mem_filter.mp w.property).2
    exact (Finset.le_sup (Finset.mem_univ c)).trans hw
  let f : S → (Fin 3 → Fin 247) := fun w c =>
    ⟨(cyclicCode p.K.val (v c).val (w.val c).val).toNat, by
      have hb := cyclicCode_bounds p.K.val (v c).val (w.val c).val
        (v c).isLt (w.val c).isLt (hc w c)
      omega⟩
  have hf : Function.Injective f := by
    intro w u heq
    apply Subtype.ext
    funext c
    apply Fin.ext
    have he := congrArg (fun z => (z c).val) heq
    have hw := cyclicCode_bounds p.K.val (v c).val (w.val c).val
      (v c).isLt (w.val c).isLt (hc w c)
    have hu := cyclicCode_bounds p.K.val (v c).val (u.val c).val
      (v c).isLt (u.val c).isLt (hc u c)
    apply cyclicCode_injective p.K.val (v c).val (w.val c).val (u.val c).val
      (v c).isLt (w.val c).isLt (u.val c).isLt hK
    change (cyclicCode p.K.val (v c).val (w.val c).val).toNat =
      (cyclicCode p.K.val (v c).val (u.val c).val).toNat at he
    omega
  have hh := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hh

theorem anchor_mem (p : SlabParams) (E : Exposed p) (i : Row p)
    (hi : i ∈ rows p E) : i ∈ (E.2.2.1 (anchor p E i)).entries := by
  have hex : ∃ v, i ∈ (E.2.2.1 v).entries := by
    simpa [rows, retained] using hi
  simp only [anchor, dite_eq_left hex]
  exact hex.choose_spec

theorem NearbyRowsStatement_holds : SFLean.Full.Torus.NearbyRowsStatement := by
  intro p hp E hE i hi
  let S := Finset.univ.filter (fun w => cellDist p (anchor p E i) w ≤ 123)
  have hsub : (rows p E).filter (fun k =>
      cellDist p (anchor p E i) (anchor p E k) ≤ 123) ⊆
      S.biUnion (fun v => (E.2.2.1 v).entries.toFinset) := by
    intro k hk
    obtain ⟨hk, hd⟩ := Finset.mem_filter.mp hk
    apply Finset.mem_biUnion.mpr
    exact ⟨anchor p E k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩,
      List.mem_toFinset.mpr (anchor_mem p E k hk)⟩
  have hlen (v : Cell p) : (E.2.2.1 v).entries.toFinset.card ≤ p.m * p.M := by
    apply (List.toFinset_card_le _).trans
    rcases (hE.1 v).2 with h | h
    · exact h.le
    · simp [h]
  calc
    _ ≤ (S.biUnion (fun v => (E.2.2.1 v).entries.toFinset)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ v ∈ S, (E.2.2.1 v).entries.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, p.m * p.M := Finset.sum_le_sum (fun v _ => hlen v)
    _ = S.card * (p.m * p.M) := by simp
    _ ≤ 247 ^ 3 * (p.m * p.M) :=
      Nat.mul_le_mul_right _ (nearby_cells_card p (by have := hp.2.2.1; omega) _)
    _ = 247 ^ 3 * p.m * p.M := (Nat.mul_assoc _ _ _).symm

end SFLean.Full.W.LTX044
