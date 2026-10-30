module

public import SFLean.Full.Entropy.Sectors
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

namespace SFLean.Full.W.ENW026
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {k : ℕ}

def sectorOperator (P : Fin k → E →L[ℂ] E) (f : Fin k → ℂ) : E →L[ℂ] E :=
  ∑ i, f i • P i

theorem sectorOperator_mul (P : Fin k → E →L[ℂ] E) (hP : OrthogonalSectors P)
    (f g : Fin k → ℂ) :
    sectorOperator P f * sectorOperator P g = sectorOperator P (fun i => f i * g i) := by
  classical
  unfold sectorOperator
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp [(hP.1 i).2, smul_smul, mul_comm]
  · intro j hj hji
    rw [hP.2.1 j i hji, smul_zero]
  · simp

theorem sectorOperator_star (P : Fin k → E →L[ℂ] E) (hP : OrthogonalSectors P)
    (f : Fin k → ℂ) :
    star (sectorOperator P f) = sectorOperator P (fun i => star (f i)) := by
  simp only [sectorOperator, star_sum, star_smul, ContinuousLinearMap.star_eq_adjoint,
    (hP.1 _).1]

def sectorIndex (k : ℕ) [NeZero k] : Fin k ≃ ZMod k :=
  (ZMod.finEquiv k).toEquiv

def sectorPhase [NeZero k] (t i : Fin k) : ℂ :=
  ZMod.stdAddChar (sectorIndex k t * sectorIndex k i)

theorem sectorPhase_star_mul [NeZero k] (t i : Fin k) :
    star (sectorPhase t i) * sectorPhase t i = 1 := by
  unfold sectorPhase
  change starRingEnd ℂ _ * _ = 1
  rw [← AddChar.inv_apply_eq_conj]
  apply inv_mul_cancel₀
  intro hz
  have hn := AddChar.norm_apply (ZMod.stdAddChar (N := k))
    (sectorIndex k t * sectorIndex k i)
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

theorem sectorPhase_sum [NeZero k] (i j : Fin k) :
    ∑ t : Fin k, sectorPhase t i * star (sectorPhase t j) =
      if i = j then (k : ℂ) else 0 := by
  classical
  have hs (t : Fin k) : sectorPhase t i * star (sectorPhase t j) =
      ZMod.stdAddChar ((sectorIndex k i - sectorIndex k j) * sectorIndex k t) := by
    change ZMod.stdAddChar _ * starRingEnd ℂ (ZMod.stdAddChar _) = _
    simp only [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv,
      ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hs]
  rw [← (sectorIndex k).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  change (∑ t : ZMod k, ZMod.stdAddChar ((sectorIndex k i - sectorIndex k j) * t)) = _
  simp_rw [mul_comm (sectorIndex k i - sectorIndex k j)]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar k)]
  by_cases hij : i = j
  · subst j
    simp [ZMod.card]
  · rw [ite_eq_right hij]
    simp only [ite_eq_right (sub_ne_zero.mpr ((sectorIndex k).injective.ne hij)), Nat.cast_zero]

theorem sectorOperator_unitary [NeZero k] (P : Fin k → E →L[ℂ] E)
    (hP : OrthogonalSectors P) (t : Fin k) :
    sectorOperator P (sectorPhase t) ∈ unitary (E →L[ℂ] E) := by
  apply Unitary.mem_iff.mpr
  rw [sectorOperator_star P hP]
  constructor
  · rw [sectorOperator_mul P hP]
    simp only [sectorPhase_star_mul, sectorOperator, one_smul, hP.2.2]
  · rw [sectorOperator_mul P hP]
    have hh (i : Fin k) : sectorPhase t i * star (sectorPhase t i) = 1 := by
      rw [mul_comm, sectorPhase_star_mul]
    simpa only [hh, sectorOperator, one_smul] using hP.2.2

theorem sectorOperator_sandwich (P : Fin k → E →L[ℂ] E) (hP : OrthogonalSectors P)
    (f : Fin k → ℂ) (T : E →L[ℂ] E) :
    sectorOperator P f * T * star (sectorOperator P f) =
      ∑ i, ∑ j, (f i * star (f j)) • (P i * T * P j) := by
  rw [sectorOperator_star P hP]
  unfold sectorOperator
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  simp only [smul_smul]

theorem sum_phase_sandwich [NeZero k] (P : Fin k → E →L[ℂ] E)
    (hP : OrthogonalSectors P) (T : E →L[ℂ] E) :
    (∑ t, sectorOperator P (sectorPhase t) * T * star (sectorOperator P (sectorPhase t))) =
      (k : ℂ) • pinch P T := by
  classical
  simp_rw [sectorOperator_sandwich P hP]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun t j =>
    (sectorPhase t _ * star (sectorPhase t j)) • (P _ * T * P j))]
  simp_rw [← Finset.sum_smul, sectorPhase_sum]
  simp [pinch, Finset.smul_sum]

theorem PinchingPhaseAverageStatement_holds : PinchingPhaseAverageStatement E := by
  classical
  intro k P hk hP
  have : NeZero k := ⟨hk.ne'⟩
  let u (t : Fin k) : unitary (E →L[ℂ] E) :=
    ⟨sectorOperator P (sectorPhase t), sectorOperator_unitary P hP t⟩
  refine ⟨fun t => Unitary.linearIsometryEquiv (u t), ?_⟩
  intro T
  have hu (t : Fin k) :
      isometricImage (Unitary.linearIsometryEquiv (u t)).toLinearIsometry T =
        sectorOperator P (sectorPhase t) * T * star (sectorOperator P (sectorPhase t)) := rfl
  simp_rw [mixture, hu, uniformWeights]
  rw [← Finset.smul_sum, sum_phase_sandwich P hP]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  simp [hk.ne']

end
end SFLean.Full.W.ENW026
