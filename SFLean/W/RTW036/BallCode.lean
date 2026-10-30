module

public import SFLean.Full.Routes.GeometryNodes
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW036

open SFLean.Full.Routes

theorem coordDist_symm {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i = coordDist y x i := by
  cases K with
  | zero =>
    change ((x.coord i : ℤ) - (y.coord i : ℤ)).natAbs =
      ((y.coord i : ℤ) - (x.coord i : ℤ)).natAbs
    omega
  | succ k => simp only [coordDist, Nat.dist_comm]

theorem cell_dist_symm {K : ℕ} (x y : Cell K) : dist x y = dist y x := by
  unfold SFLean.Full.Routes.dist
  congr 1
  funext i
  exact coordDist_symm x y i

theorem displacement_size {K : ℕ} (x y : Cell K) (i : Fin 3) :
    (y.coord i - x.coord i).valMinAbs.natAbs = coordDist x y i := by
  cases K with
  | zero =>
    change ((y.coord i : ℤ) - (x.coord i : ℤ)).natAbs =
      ((x.coord i : ℤ) - (y.coord i : ℤ)).natAbs
    omega
  | succ k =>
    by_cases h : (x.coord i).val ≤ (y.coord i).val
    · rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h]
      simp only [coordDist, Nat.dist_eq_sub_of_le h]
    · have h' : (y.coord i).val ≤ (x.coord i).val := by omega
      rw [show y.coord i - x.coord i = -(x.coord i - y.coord i) by abel,
        ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h']
      simp only [coordDist, Nat.dist_eq_sub_of_le_right h']

def stepCell {K : ℕ} (r : ℕ) (x : Cell K) (c : Fin 3 → Fin (2*r+1)) : Cell K :=
  ⟨fun i => x.coord i + ((c i : ℕ) : ZMod K) - (r : ZMod K)⟩

theorem cell_coord_injective {K : ℕ} : Function.Injective (Cell.coord (K := K)) := by
  rintro ⟨a⟩ ⟨b⟩ h
  cases h
  rfl

def stepChoices {K : ℕ} (r : ℕ) (x : Cell K) : Finset (Cell K) :=
  Finset.univ.image (stepCell r x)

theorem stepChoices_card_le {K : ℕ} (r : ℕ) (x : Cell K) :
    (stepChoices r x).card ≤ (2*r+1)^3 := by
  classical
  calc
    _ ≤ (Finset.univ : Finset (Fin 3 → Fin (2*r+1))).card := Finset.card_image_le
    _ = _ := by simp

theorem mem_stepChoices {K : ℕ} (r : ℕ) (x y : Cell K)
    (h : SFLean.Full.Routes.dist x y ≤ r) : y ∈ stepChoices r x := by
  classical
  let d (i : Fin 3) : ℤ := (y.coord i - x.coord i).valMinAbs
  have hd (i : Fin 3) : (d i).natAbs ≤ r := by
    rw [displacement_size]
    exact (Finset.le_sup (Finset.mem_univ i)).trans h
  let c (i : Fin 3) : Fin (2*r+1) := ⟨(d i + r).toNat, by
    have := hd i
    omega⟩
  refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
  apply cell_coord_injective
  funext i
  have hc : ((c i : ℕ) : ℤ) - r = d i := by
    have := hd i
    dsimp [c]
    omega
  change x.coord i + ((c i : ℕ) : ZMod K) - r = y.coord i
  calc
    _ = x.coord i + (((c i : ℕ) : ℤ) - r : ℤ) := by
      simp only [Int.cast_sub, Int.cast_natCast, add_sub_assoc]
    _ = x.coord i + (y.coord i - x.coord i) := by
      rw [hc]
      change x.coord i + ((y.coord i - x.coord i).valMinAbs : ZMod K) = _
      rw [ZMod.coe_valMinAbs]
    _ = y.coord i := by abel

end SFLean.Full.W.RTW036
