module

public import SFLean.Full.Routes.Core

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

theorem coord_neighbor {K : ℕ} (x y : Cell K) (i : Fin 3)
    (h : coordDist x y i ≤ 1) :
    y.coord i = x.coord i-1 ∨ y.coord i = x.coord i ∨ y.coord i = x.coord i+1 := by
  cases K with
  | zero =>
    let a : ℤ := x.coord i
    let b : ℤ := y.coord i
    have hh : Int.natAbs (a-b) ≤ 1 := h
    have hh' : |a-b| ≤ (1:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hh
    have hlo := (abs_le.mp hh').1
    have hhi := (abs_le.mp hh').2
    change b = a-1 ∨ b = a ∨ b = a+1
    omega
  | succ k =>
    let a := x.coord i
    let b := y.coord i
    have ha : a.val < k+1 := ZMod.val_lt a
    have hb : b.val < k+1 := ZMod.val_lt b
    change min (Nat.dist a.val b.val) (k+1-Nat.dist a.val b.val) ≤ 1 at h
    have hz : ((k+1:ℕ) : ZMod (k+1)) = 0 := by simp
    have hval (z : ZMod (k+1)) : (z.val : ZMod (k+1)) = z := ZMod.natCast_zmod_val z
    rcases le_total a.val b.val with hab | hba
    · rw [Nat.dist_eq_sub_of_le hab] at h
      have hd : b.val = a.val ∨ b.val = a.val+1 ∨ b.val = a.val+k := by omega
      rcases hd with hd | hd | hd
      · exact Or.inr (Or.inl (by simpa only [hval] using congrArg (fun n : ℕ => (n:ZMod (k+1))) hd))
      · right; right
        simpa only [Nat.cast_add, Nat.cast_one, hval] using
          congrArg (fun n : ℕ => (n:ZMod (k+1))) hd
      · left
        have hc := congrArg (fun n : ℕ => (n:ZMod (k+1))) hd
        have hk : (k : ZMod (k+1))+1 = 0 := by exact_mod_cast hz
        simp only [Nat.cast_add, hval] at hc
        change b = a-1
        linear_combination hc + hk
    · rw [Nat.dist_eq_sub_of_le_right hba] at h
      have hd : b.val = a.val ∨ a.val = b.val+1 ∨ a.val = b.val+k := by omega
      rcases hd with hd | hd | hd
      · exact Or.inr (Or.inl (by simpa only [hval] using congrArg (fun n : ℕ => (n:ZMod (k+1))) hd))
      · left
        have hc := congrArg (fun n : ℕ => (n:ZMod (k+1))) hd
        simp only [Nat.cast_add, Nat.cast_one, hval] at hc
        change b = a-1
        linear_combination -hc
      · right; right
        have hc := congrArg (fun n : ℕ => (n:ZMod (k+1))) hd
        have hk : (k : ZMod (k+1))+1 = 0 := by exact_mod_cast hz
        simp only [Nat.cast_add, hval] at hc
        change b = a+1
        linear_combination -hc - hk

def localAdj {K : ℕ} (x y : Cell K) : Prop :=
  ∀ i, y.coord i = x.coord i-1 ∨ y.coord i = x.coord i ∨ y.coord i = x.coord i+1

theorem localAdj_symm {K : ℕ} : ∀ ⦃x y : Cell K⦄, localAdj x y → localAdj y x := by
  intro x y h i
  rcases h i with hi | hi | hi
  · right; right; rw [hi]; ring
  · right; left; exact hi.symm
  · left; rw [hi]; ring

theorem dist_one_localAdj {K : ℕ} (x y : Cell K) (h : dist x y ≤ 1) : localAdj x y := by
  intro i
  apply coord_neighbor
  exact (Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)).trans h

def neighborCode {K : ℕ} (x : Cell K) (d : Fin 3 → Fin 3) : Cell K :=
  ⟨fun i => x.coord i + ((d i).val:ℕ)-1⟩

def neighbors {K : ℕ} (x : Cell K) : Finset (Cell K) :=
  Finset.univ.image (neighborCode x)

theorem neighbors_card {K : ℕ} (x : Cell K) : (neighbors x).card ≤ 27 := by
  exact (Finset.card_image_le).trans (by simp)

theorem localAdj_mem_neighbors {K : ℕ} (x y : Cell K) (h : localAdj x y) : y ∈ neighbors x := by
  have hc : ∀ i, ∃ d : Fin 3, x.coord i + (d.val:ℕ)-1 = y.coord i := by
    intro i
    rcases h i with hi | hi | hi
    · exact ⟨0, by simpa using hi.symm⟩
    · exact ⟨1, by simpa using hi.symm⟩
    · refine ⟨2, ?_⟩
      simpa [hi] using (show x.coord i+2-1 = x.coord i+1 by ring)
  choose d hd using hc
  apply Finset.mem_image.mpr
  refine ⟨d, Finset.mem_univ _, ?_⟩
  cases y with
  | mk cy =>
    change Cell.mk _ = Cell.mk cy
    congr 1
    exact funext hd

end SFLean.Full.W.RTW082
