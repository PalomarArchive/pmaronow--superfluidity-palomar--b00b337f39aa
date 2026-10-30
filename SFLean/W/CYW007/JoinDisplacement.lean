module

public import SFLean.Full.Cycles.Measurability
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.CYW007

open SFLean.Full.Defs.Paths SFLean.Full.Cycles

/-- The time in the joined path corresponding to a time on its i-th leg. -/
def legTime {m : ℕ} (hm : 0 < m) (i : Fin m) (t : Time) : Time :=
  ⟨((i.val : ℝ) + t.val) / (m : ℝ),
    div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast hm : (0 : ℝ) < m)).2 (by
      have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
      linarith [t.property.2])⟩

theorem legTime_continuous {m : ℕ} (hm : 0 < m) (i : Fin m) :
    Continuous (legTime hm i) := by
  unfold legTime
  fun_prop

theorem legTime_scaled {m : ℕ} (hm : 0 < m) (i : Fin m) (t : Time) :
    (m : ℝ) * (legTime hm i t).val = (i.val : ℝ) + t.val := by
  have hne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [legTime, mul_div_cancel₀ _ hne]

theorem segmentIndex_legTime {m : ℕ} (hm : 0 < m) (i : Fin m) (t : Time)
    (ht : t.val < 1) : segmentIndex m (legTime hm i t) = i.val := by
  have hfloor : ⌊(m : ℝ) * (legTime hm i t).val⌋₊ = i.val := by
    rw [legTime_scaled]
    apply (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) t.property.1)).2
    constructor <;> linarith [t.property.1]
  change min (m - 1) _ = i.val
  rw [hfloor, min_eq_right (by omega)]

theorem segmentTime_legTime {m : ℕ} (hm : 0 < m) (i : Fin m) (t : Time)
    (ht : t.val < 1) : segmentTime m (legTime hm i t) = t := by
  apply Subtype.ext
  change max 0 (min 1 ((m : ℝ) * (legTime hm i t).val -
    (segmentIndex m (legTime hm i t) : ℝ))) = t.val
  rw [legTime_scaled, segmentIndex_legTime hm i t ht]
  simp [min_eq_right t.property.2, max_eq_right t.property.1]

theorem joinEval_legTime_lt {m : ℕ} (hm : 0 < m) (L : Length)
    (x : ConfigurationPath m L) (i : Fin m) (t : Time) (ht : t.val < 1) :
    joinEval m L x (legTime hm i t) = x t i := by
  simp only [joinEval, dite_eq_left hm, segmentTime_legTime hm i t ht]
  exact congrArg (x t) (Fin.ext (segmentIndex_legTime hm i t ht))

theorem dense_time_lt_one : Dense (Iio (1 : Time)) := by
  intro t
  rw [closure_Iio' (show (Iio (1 : Time)).Nonempty from
    ⟨0, by change (0 : ℝ) < 1; exact zero_lt_one⟩)]
  exact t.property.2

/-- Restriction to a leg recovers its original path, including both endpoints. -/
theorem joinLoop_legTime (hc : JoinContinuityStatement) {m : ℕ} (hm : 0 < m)
    (L : Length) (x : ConfigurationPath m L) (hx : cyclicEndpoints m L x)
    (i : Fin m) (t : Time) : joinLoop m L x (legTime hm i t) = x t i := by
  have heq : (fun u => joinLoop m L x (legTime hm i u)) = fun u => x u i := by
    apply Continuous.ext_on dense_time_lt_one
      ((joinLoop m L x).continuous.comp (legTime_continuous hm i)) (by fun_prop)
    intro u hu
    exact (joinLoop_apply hc m L x hx _).trans (joinEval_legTime_lt hm L x i u hu)
  exact congrFun heq t

/-- The boundaries of the m equal intervals in the joined path. -/
def boundaryTime {m : ℕ} (hm : 0 < m) (j : Fin (m + 1)) : Time :=
  ⟨(j.val : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast hm : (0 : ℝ) < m)).2 (by
      exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩

theorem legTime_zero {m : ℕ} (hm : 0 < m) (i : Fin m) :
    legTime hm i zeroTime = boundaryTime hm i.castSucc := by
  apply Subtype.ext
  simp [legTime, boundaryTime, zeroTime]

theorem legTime_one {m : ℕ} (hm : 0 < m) (i : Fin m) :
    legTime hm i oneTime = boundaryTime hm i.succ := by
  apply Subtype.ext
  simp [legTime, boundaryTime, oneTime, Nat.cast_add, Nat.cast_one]

theorem boundaryTime_zero {m : ℕ} (hm : 0 < m) :
    boundaryTime hm 0 = zeroTime := by
  apply Subtype.ext
  simp [boundaryTime, zeroTime]

theorem boundaryTime_last {m : ℕ} (hm : 0 < m) :
    boundaryTime hm (Fin.last m) = oneTime := by
  have hne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  apply Subtype.ext
  simp [boundaryTime, oneTime, hne]

theorem sum_adjacent {A : Type*} [AddCommGroup A] (m : ℕ) (f : Fin (m + 1) → A) :
    (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
  rw [Finset.sum_sub_distrib]
  apply sub_eq_sub_iff_add_eq_add.mpr
  calc
    _ = ∑ i, f i := by rw [Fin.sum_univ_succ]; exact add_comm _ _
    _ = _ := by rw [Fin.sum_univ_castSucc]; exact add_comm _ _

/-- Restrict a continuous Euclidean path to one of the joined time intervals. -/
def legLift {m : ℕ} (hm : 0 < m) (i : Fin m) (z : C(Time, R3)) : C(Time, R3) :=
  ⟨fun t => z (legTime hm i t), z.continuous.comp (legTime_continuous hm i)⟩

theorem legLift_isLift (hc : JoinContinuityStatement) {m : ℕ} (hm : 0 < m)
    (L : Length) (x : ConfigurationPath m L) (hx : cyclicEndpoints m L x)
    (z : C(Time, R3)) (hz : isLift L (joinLoop m L x) z) (i : Fin m) :
    isLift L (particlePath m L x i) (legLift hm i z) := by
  intro t c
  exact (hz (legTime hm i t) c).trans (congrFun (joinLoop_legTime hc hm L x hx i t) c)

theorem displacement_from_lift (he : LiftExistsStatement)
    (hu : LiftDisplacementUniqueStatement) (L : Length) (γ : Loop L)
    (z : C(Time, R3)) (hz : isLift L γ z) :
    displacement L γ = z oneTime - z zeroTime := by
  exact hu L γ (liftedPath L γ) z (Classical.epsilon_spec (he L γ)) hz

theorem JoinDisplacementStatement_holds : SFLean.Full.Cycles.JoinDisplacementStatement := by
  intro hc he hu m L x hx
  by_cases hm : 0 < m
  · obtain ⟨z, hz⟩ := he L (joinLoop m L x)
    rw [displacement_from_lift he hu L (joinLoop m L x) z hz]
    calc
      z oneTime - z zeroTime = ∑ i : Fin m,
          (z (boundaryTime hm i.succ) - z (boundaryTime hm i.castSucc)) := by
        simpa only [boundaryTime_last, boundaryTime_zero] using
          (sum_adjacent m (fun j => z (boundaryTime hm j))).symm
      _ = ∑ i, displacement L (particlePath m L x i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [displacement_from_lift he hu L (particlePath m L x i)
          (legLift hm i z) (legLift_isLift hc hm L x hx z hz i)]
        change z (boundaryTime hm i.succ) - z (boundaryTime hm i.castSucc) =
          z (legTime hm i oneTime) - z (legTime hm i zeroTime)
        rw [legTime_one, legTime_zero]
  · have hm0 : m = 0 := by omega
    subst m
    have hz : isLift L (joinLoop 0 L x) 0 := by
      intro t c
      rw [joinLoop_apply hc 0 L x hx t]
      simp [joinEval]
    rw [displacement_from_lift he hu L (joinLoop 0 L x) 0 hz]
    simp

end SFLean.Full.W.CYW007
