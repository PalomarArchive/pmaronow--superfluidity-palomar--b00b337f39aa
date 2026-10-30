module

public import SFLean.Full.Cycles.GeometryNodes

@[expose] public section

noncomputable section
namespace SFLean.Full.W.CYW008
open SFLean.Full.Cycles SFLean.Full.Defs.Paths

theorem perm_power_rotate {N m : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N)
    (hret : (π ^ m) i = i) (j : Fin m) :
    π ((π ^ j.val) i) = (π ^ (finRotate m j).val) i := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    by_cases hj : j.val < m
    · rw [finRotate_of_lt hj]
      simp only [pow_succ', Equiv.Perm.mul_apply]
    · have he : j = Fin.last m := Fin.ext
        (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_gt hj))
      subst j
      rw [finRotate_last]
      simpa only [Fin.val_last, Fin.val_zero, pow_zero, Equiv.Perm.one_apply,
        pow_succ', Equiv.Perm.mul_apply] using hret

theorem CycleEndpointsStatement_holds : SFLean.Full.Cycles.CycleEndpointsStatement := by
  intro ho N L s hs i j
  change s.2 oneTime (cycleLabels (permutation s.1) i j) =
    s.2 zeroTime (cycleLabels (permutation s.1) i (finRotate _ j))
  rw [hs]
  apply congrArg (s.2 zeroTime)
  exact perm_power_rotate (permutation s.1) i (ho N (permutation s.1) i).2.2 j

end SFLean.Full.W.CYW008
