module

public import SFLean.Full.Routes.DonorProofs
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace SFLean.Full.W.RTW049

open SFLean.Full.Routes

theorem perturb_coarse_bounds (n : ℕ) (hn : 2 ≤ n) (ω : Noise) (j : Fin 2) (s : ℕ) :
    -(n : ℤ) ≤ perturb n ω j s ∧ perturb n ω j s ≤ n := by
  have hp : |position ω j (min s (n-s))| ≤ (min s (n-s) : ℕ) / (2 : ℝ) :=
    OAI.HardSphere.DyadicSkeleton.position_abs_le ω j (min s (n-s))
  have hm : ((min s (n-s) : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (Nat.min_le_right s (n-s)).trans (Nat.sub_le n s)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlo := Int.lt_floor_add_one (position ω j (min s (n-s)) / 8)
  have hhi := Int.floor_le (position ω j (min s (n-s)) / 8)
  have hb : -(n : ℝ) ≤ (perturb n ω j s : ℝ) ∧ (perturb n ω j s : ℝ) ≤ n := by
    unfold perturb
    constructor <;> linarith [(abs_le.mp hp).1, (abs_le.mp hp).2]
  exact_mod_cast hb

theorem areaBase_box (H : ℕ) (hH : 2^14 ≤ H) (ω : AreaSeed H) (b : Fin 4)
    (s : ℕ) (hs : s ≤ H/64) (i : Fin 3) :
    -3 * (H/64 : ℕ) ≤ intCoord (areaBase H ω b s) i ∧
      intCoord (areaBase H ω b s) i ≤ 3 * (H/64 : ℕ) := by
  have hn : 2 ≤ H/64 := by omega
  have hd := perturb_coarse_bounds (H/64) hn (ω.2 b) 0 s
  have he := perturb_coarse_bounds (H/64) hn (ω.2 b) 1 s
  have hs' : (s : ℤ) ≤ (H/64 : ℕ) := by exact_mod_cast hs
  have hs0 : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  have hn0 : (0 : ℤ) ≤ (H/64 : ℕ) := Int.natCast_nonneg _
  fin_cases b <;> fin_cases i <;> simp [areaBase, intCoord, ofInt] at * <;> omega

theorem areaRoot_bounds (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex) (ω : AreaSeed H)
    (i : Fin 3) :
    intCoord x i + ((H+2)/3 : ℕ) ≤ intCoord (areaRoot H x ω) i ∧
      intCoord (areaRoot H x ω) i ≤ intCoord x i + (H/2 : ℕ) := by
  have hv := (ω.1 i).isLt
  have he : (H+2)/3 ≤ H/2 := by omega
  change intCoord x i + ((H+2)/3 : ℕ) ≤
      intCoord x i + ((H+2)/3 : ℕ) + ((ω.1 i).val : ℤ) ∧
    intCoord x i + ((H+2)/3 : ℕ) + ((ω.1 i).val : ℤ) ≤ intCoord x i + (H/2 : ℕ)
  constructor <;> omega

end SFLean.Full.W.RTW049
