module

public import SFLean.W.RTW046.Perturbation
public import SFLean.W.RTW046.Joining

@[expose] public section

noncomputable section
namespace SFLean.Full.W.RTW046
open SFLean.Full.Routes

def lowerBase (H : ℕ) (ω : AreaSeed H) : ℕ → Vertex :=
  joinedBase (H/64) (areaBase H ω 0) (areaBase H ω 1)

def upperBase (H : ℕ) (ω : AreaSeed H) : ℕ → Vertex :=
  joinedBase (H/64) (areaBase H ω 2) (areaBase H ω 3)

lemma areaBase_joins (H : ℕ) (ω : AreaSeed H) :
    areaBase H ω 0 (H/64) = areaBase H ω 1 0 ∧
    areaBase H ω 2 (H/64) = areaBase H ω 3 0 ∧
    areaBase H ω 3 (H/64) = areaBase H ω 0 0 ∧
    areaBase H ω 1 (H/64) = areaBase H ω 2 0 := by
  simp [areaBase, two_mul]

lemma areaBase_signs (H : ℕ) (ω : AreaSeed H) (s : ℕ) (hs : s ≤ H/64) :
    intCoord (areaBase H ω 0 s) 1 ≤ -(s:ℤ) ∧
    intCoord (areaBase H ω 1 s) 1 ≤ -((H/64:ℕ):ℤ)+s ∧
    (s:ℤ) ≤ intCoord (areaBase H ω 2 s) 1 ∧
    ((H/64:ℕ):ℤ)-s ≤ intCoord (areaBase H ω 3 s) 1 := by
  have h0 := perturb_bounds (H/64) (ω.2 0) 0 s
  have h1 := perturb_bounds (H/64) (ω.2 1) 0 s
  have h2 := perturb_bounds (H/64) (ω.2 2) 0 s
  have h3 := perturb_bounds (H/64) (ω.2 3) 0 s
  have hm0 : ((min s (H/64-s):ℕ):ℤ) ≤ s := by exact_mod_cast Nat.min_le_left s (H/64-s)
  have hm1 : ((min s (H/64-s):ℕ):ℤ) ≤ ((H/64:ℕ):ℤ)-s := by
    have h : ((min s (H/64-s):ℕ):ℤ) ≤ ((H/64-s:ℕ):ℤ) := by
      exact_mod_cast Nat.min_le_right s (H/64-s)
    simpa only [Nat.cast_sub hs] using h
  norm_num [areaBase]
  omega

lemma lowerBase_x (H : ℕ) (ω : AreaSeed H) (s : ℕ) :
    intCoord (lowerBase H ω s) 0 = (s:ℤ) := by
  unfold lowerBase joinedBase
  split_ifs with hs
  · simp [areaBase]
  · simp [areaBase, Nat.cast_sub (by omega : H/64 ≤ s)]

lemma upperBase_x (H : ℕ) (ω : AreaSeed H) (s : ℕ) :
    intCoord (upperBase H ω s) 0 = ((H/64+H/64:ℕ):ℤ)-s := by
  unfold upperBase joinedBase
  split_ifs with hs
  · simp [areaBase]
    ring
  · simp [areaBase, Nat.cast_sub (by omega : H/64 ≤ s)]
    ring

lemma lowerBase_y (H : ℕ) (ω : AreaSeed H) (s : ℕ) (hs : s ≤ H/64+H/64) :
    intCoord (lowerBase H ω s) 1 ≤ -min (s:ℤ) (((H/64+H/64:ℕ):ℤ)-s) := by
  unfold lowerBase joinedBase
  split_ifs with hh
  · have hy := (areaBase_signs H ω s (by omega)).1
    push_cast
    omega
  · have hy := (areaBase_signs H ω (s-H/64) (by omega)).2.1
    have he : ((s-H/64:ℕ):ℤ) = (s:ℤ)-(H/64:ℕ) := Nat.cast_sub (by omega)
    push_cast
    omega

lemma upperBase_y (H : ℕ) (ω : AreaSeed H) (s : ℕ) (hs : s ≤ H/64+H/64) :
    min (s:ℤ) (((H/64+H/64:ℕ):ℤ)-s) ≤ intCoord (upperBase H ω s) 1 := by
  unfold upperBase joinedBase
  split_ifs with hh
  · have hy := (areaBase_signs H ω s (by omega)).2.2.1
    push_cast
    omega
  · have hy := (areaBase_signs H ω (s-H/64) (by omega)).2.2.2
    have he : ((s-H/64:ℕ):ℤ) = (s:ℤ)-(H/64:ℕ) := Nat.cast_sub (by omega)
    push_cast
    omega

lemma areaBase_endpoints (H : ℕ) (ω : AreaSeed H) :
    lowerBase H ω 0 = upperBase H ω (H/64+H/64) ∧
    lowerBase H ω (H/64+H/64) = upperBase H ω 0 := by
  have hj := areaBase_joins H ω
  simp only [lowerBase, upperBase, joinedBase_left hj.1 (Nat.zero_le _),
    joinedBase_left hj.2.1 (Nat.zero_le _), joinedBase_right]
  exact ⟨hj.2.2.1.symm, hj.2.2.2⟩

end SFLean.Full.W.RTW046
