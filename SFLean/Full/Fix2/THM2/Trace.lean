module

public import SFLean.Full.Fix2.THM2.Physical

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Fix2.THM2
open SFLean.Full.Thermal.Slab SFLean.Full.Defs.Paths

def ColorFieldBoundStatementV2 : Prop :=
  ∃ C0min : ℝ, 0 < C0min ∧ ∀ (s : Spatial) (k : KernelConstants),
    kernelConstantsValid k → ∀ C0 : ℝ, C0min ≤ C0 → ColorFieldBoundStatement s k C0
def FieldDerivativeStatementV2 (q : Parameters) : Prop :=
  basicRanges q → CanonicalPositivityStatement q → FieldDerivativeStatement q
def IdealGrandTraceStatementV2 : Prop :=
  ∃ Cmin : ℝ, 0 < Cmin ∧ ∀ q k C, basicRanges q → kernelConstantsValid k →
    Cmin ≤ C → IdealGrandTraceStatement q k C
def IdealGrandProductStatementV2 (q : Parameters) (k : KernelConstants) (C : ℝ) : Prop :=
  basicRanges q → kernelConstantsValid k → 0 ≤ C →
    (∀ n : ℕ, 1 ≤ beta q*gap k q n/2) →
    Summable (fun n : ℕ => ((n:ℝ)+1)^3*Real.exp (-(k.m0+n)/(2*delta q*q.T))) →
    IdealGrandTraceStatement q k C → IdealGrandProductStatement q k C

theorem idealGrandProductV2 (q : Parameters) (k : KernelConstants) (C : ℝ) :
    IdealGrandProductStatementV2 q k C := by
  intro hq _hk hC hgap hsum htrace A nstar hA hl
  let f : ℕ → ℝ := fun n => ((n:ℝ)+1)^3*Real.exp (-(k.m0+n)/(2*delta q*q.T))
  let M : ℝ := C*A.card*(heatCorrection q.geometry+q.T^(3/2:ℝ))
  have hc : 0 ≤ heatCorrection q.geometry := by
    cases hg : q.geometry with
    | torus L => exact inv_nonneg.mpr (pow_pos L.property 3).le
    | container U => exact le_rfl
  have hT : 0 < q.T := hq.2.2.2.2.2.1
  have hM : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _))
      (add_nonneg hc (Real.rpow_nonneg hT.le _))
  have hfin : (∑ n : Fin (nstar+1), f n) ≤ gapSum k q := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hsum.sum_le_tsum _ (fun n _ => by dsimp [f]; positivity)
  calc
    _ ≤ ∏ n : Fin (nstar+1), ENNReal.ofReal (Real.exp (M*f n)) := by
      apply Finset.prod_le_prod
      intro n _
      convert htrace A (n:ℕ) hA hl (hgap n) using 1
      congr 2
      dsimp [M, f]
      ring
    _ = ENNReal.ofReal (Real.exp (M*∑ n : Fin (nstar+1), f n)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
        ← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hfin hM

theorem fieldDerivative_atV2 (q : Parameters) (hq : basicRanges q)
    (hZ : CanonicalPositivityStatement q) (h : FieldDerivativeStatementV2 q) :
    FieldDerivativeStatement q := h hq hZ

end SFLean.Full.Fix2.THM2
