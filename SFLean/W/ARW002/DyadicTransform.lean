module

public import SFLean.Full.Area.AlgebraNodes
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SFLean.Full.W.ARW002

open SFLean.Full.Defs.Paths SFLean.Full.Area

/-- At a vertex of the dyadic polygon, the mesh clipping is inactive. -/
theorem meshTime_value (m k : ℕ) (hk : k ≤ 2 ^ m) :
    (meshTime m k).val = (k : ℝ) / (2 : ℝ) ^ m := by
  change min 1 ((k : ℝ) / (2 : ℝ) ^ m) = _
  apply min_eq_right
  apply (div_le_one (by positivity : (0 : ℝ) < 2 ^ m)).2
  exact_mod_cast hk

/-- Time reversal reflects each dyadic polygon vertex. -/
theorem reverseTime_meshTime (m k : ℕ) (hk : k ≤ 2 ^ m) :
    reverseTime (meshTime m k) = meshTime m (2 ^ m - k) := by
  apply Subtype.ext
  change 1 - (meshTime m k).val = (meshTime m (2 ^ m - k)).val
  rw [meshTime_value m k hk, meshTime_value m _ (Nat.sub_le _ _)]
  rw [Nat.cast_sub hk]
  simp only [Nat.cast_pow, Nat.cast_ofNat, sub_div]
  rw [div_self (by positivity : (2 : ℝ) ^ m ≠ 0)]

theorem dyadicPolygon_affinePath (m : ℕ) (c : ℝ) (v : R3) (x : Path) :
    dyadicPolygon m (affinePath c v x) =
      fun k => c • dyadicPolygon m x k + v := rfl

theorem dyadicPolygon_rotatePath (m : ℕ) (Q : Orthogonal) (x : Path) :
    dyadicPolygon m (rotatePath Q x) = fun k => Q (dyadicPolygon m x k) := rfl

theorem dyadicPolygon_reversePath (m : ℕ) (x : Path) :
    dyadicPolygon m (reversePath x) = fun k => dyadicPolygon m x k.rev := by
  funext k
  change x (reverseTime (meshTime m k.val)) = x (meshTime m k.rev.val)
  rw [reverseTime_meshTime m k.val (Nat.le_of_lt_succ k.is_lt)]
  congr 2
  simp only [Fin.val_rev, Nat.add_sub_add_right]

/-- The three polygon transformation laws hold for the fixed dyadic sums. -/
theorem DyadicTransformStatement_holds : SFLean.Full.Area.DyadicTransformStatement := by
  intro hsimilarity hrotation hreversal hpolygon
  refine ⟨?_, ?_, ?_⟩
  · intro m a v c x
    rw [hpolygon, dyadicPolygon_affinePath, hsimilarity, ← hpolygon]
  · intro m a Q x
    rw [hpolygon, dyadicPolygon_rotatePath, hrotation, ← hpolygon]
  · intro m a x
    rw [hpolygon, dyadicPolygon_reversePath, hreversal, ← hpolygon]

end SFLean.Full.W.ARW002
