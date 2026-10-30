module

public import SFLean.Full.Fix2.SAND.Paths

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.F2SAN005

open SFLean.Full.Defs.Paths (R3)
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Thermal.Slab
open SFLean.Full.Fix2.SAND

def binWeight (P : PathJob) (n : Fin (P.nstar + 1)) (z : SinglePath) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (P.lam * visitsTo P.q.geometry P.sites z) - 1) *
    if pathEvent P.s P.q P.event z ∧ exitCount z = n then 1 else 0

def assignmentWeight (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1))
    (w : Path P.q.N) : ℝ≥0∞ :=
  ∏ i, match σ i with
    | none => 1
    | some n => binWeight P n (particle w i)

theorem sum_binWeight (P : PathJob) (z : SinglePath) :
    (∑ n, binWeight P n z) =
      ENNReal.ofReal (Real.exp (P.lam * visitsTo P.q.geometry P.sites z) - 1) *
        if pathEvent P.s P.q P.event z ∧ exitCount z ≤ P.nstar then 1 else 0 := by
  by_cases h : pathEvent P.s P.q P.event z ∧ exitCount z ≤ P.nstar
  · let n : Fin (P.nstar + 1) := ⟨exitCount z, Nat.lt_succ_of_le h.2⟩
    rw [ite_eq_left h]
    have heq : (∑ m, binWeight P m z) = binWeight P n z := by
      apply Finset.sum_eq_single n
      · intro m _ hmn
        have hm : exitCount z ≠ (m : ℕ) := by
          intro heq
          exact hmn (Fin.ext heq.symm)
        simp [binWeight, hm]
      · simp
    simpa [binWeight, n, h.1] using heq
  · rw [ite_eq_right h, mul_zero]
    apply Finset.sum_eq_zero
    intro n _
    have hn : ¬(pathEvent P.s P.q P.event z ∧ exitCount z = (n : ℕ)) := by
      rintro ⟨he, hn⟩
      apply h
      exact ⟨he, hn ▸ Nat.le_of_lt_succ n.isLt⟩
    simp [binWeight, hn]

theorem weight_expansion (P : PathJob) (w : Path P.q.N) :
    P.weight w = ∑ σ : Assignment P.q.N (P.nstar + 1), assignmentWeight P σ w := by
  let f (i : Fin P.q.N) (c : Option (Fin (P.nstar + 1))) : ℝ≥0∞ :=
    match c with
    | none => 1
    | some n => binWeight P n (particle w i)
  have h := Fintype.prod_sum f
  simpa only [f, Fintype.sum_option, sum_binWeight, PathJob.weight, assignmentWeight] using h

theorem valid_delta_pos (P : PathJob) (hP : P.Valid) : 0 < delta P.q := by
  exact mul_pos (by norm_num) hP.2.1.2.2.2.2.2.2.1

theorem valid_kernelJob (P : PathJob) (hP : P.Valid)
    (n : ℕ) (x y : R3) :
    kernelJobValid P.s P.constants ⟨P.q, P.sites, P.event, P.lam, n, x, y⟩ := by
  rcases hP with ⟨_, hq, ha, hs, hf, hA, hl, hL, _⟩
  exact ⟨hq, ha, hs, hf, hA, hl, hL⟩

theorem cutoff_nonneg (g : Geometry) (A : Finset Site) (n : ℕ) (x : R3) :
    0 ≤ cutoff g A n x := le_max_left _ _

theorem cutoff_le_one (g : Geometry) (A : Finset Site) (n : ℕ) (x : R3) :
    cutoff g A n x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ell_nonneg (P : PathJob) (hP : P.Valid) (n : ℕ) :
    0 ≤ ell P.constants P.q P.event P.lam n := by
  rcases hP with ⟨hk, hq, _, _, _, _, _, hL, _⟩
  have ht : 0 < P.q.t := hq.2.2.2.2.2.2.1
  have hD : 0 < density P.q := lt_trans (by norm_num) hq.2.2.2.1
  have he : 0 ≤ SFLean.Full.Thermal.Slab.epsilon P.constants P.q P.event := by
    cases P.event <;> simp only [SFLean.Full.Thermal.Slab.epsilon]
    · positivity
    · exact mul_nonneg hk.1.le (Real.exp_pos _).le
    · exact mul_nonneg (hk.2.2.2 _ ht).le (Real.rpow_nonneg hD.le _)
  unfold ell markFactor rareFactor
  positivity

theorem geometry_weight_nonneg (P : PathJob) (hP : P.Valid)
    (n : Fin (P.nstar + 1)) : 0 ≤ P.geometry.weight n := by
  exact mul_nonneg (ell_nonneg P hP n) (Real.exp_pos _).le

theorem colorAmplitude_nonneg (P : PathJob)
    (σ : Assignment P.q.N (P.nstar + 1)) (x : Configuration R3 P.q.N) :
    0 ≤ colorAmplitude P.geometry σ x := by
  apply Finset.prod_nonneg
  intro i _
  cases σ i with
  | none => norm_num
  | some n => exact mul_nonneg (Real.sqrt_nonneg _) (cutoff_nonneg _ _ _ _)

theorem single_marked_bound (P : PathJob) (hP : P.Valid)
    (hsingle : MarkedKernelStatement P.s P.constants)
    (n : Fin (P.nstar + 1)) (x y : R3) :
    (∫⁻ w, binWeight P n (particle w 0)
      ∂freeBridge P.q.geometry 1 (delta P.q) (fun _ => x) (fun _ => y)) ≤
      ENNReal.ofReal (ell P.constants P.q P.event P.lam n) *
        ENNReal.ofReal (P.geometry.cutoff n x * P.geometry.cutoff n y) *
        auxiliaryKernel P.q.geometry P.sites n (3 * delta P.q) x y := by
  exact hsingle ⟨P.q, P.sites, P.event, P.lam, n, x, y⟩ (valid_kernelJob P hP n x y)

end SFLean.Full.W.F2SAN005
