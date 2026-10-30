module

public import SFLean.Full.Routes.Splits
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open scoped BigOperators

namespace SFLean.Full.W.RTW085

def rejectionMajorant (m : ℕ) : ℝ :=
  8 * (m + 1 : ℝ)^3 * (1/2 : ℝ)^m

theorem rejectionMajorant_nonneg (m : ℕ) : 0 ≤ rejectionMajorant m := by
  unfold rejectionMajorant
  positivity

theorem rejectionMajorant_summable : Summable rejectionMajorant := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 3
    (by norm_num : ‖(1/2 : ℝ)‖ < 1)
  have hs := ((summable_nat_add_iff 1).mpr h).mul_left 16
  convert hs using 1
  funext m
  simp only [rejectionMajorant, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem squareWeight_bound (m : ℕ) :
    0 ≤ (m+1 : ℝ)^2 ∧ (m+1 : ℝ)^2 ≤ 8*(m+1 : ℝ)^3 := by
  have hm : 1 ≤ (m+1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  constructor
  · positivity
  · nlinarith [sq_nonneg (m+1 : ℝ),
      mul_le_mul_of_nonneg_left hm (sq_nonneg (m+1 : ℝ))]

theorem fillWeight_bound (m : ℕ) :
    0 ≤ (2*(m+1 : ℝ)-1)^3 ∧ (2*(m+1 : ℝ)-1)^3 ≤ 8*(m+1 : ℝ)^3 := by
  have hm : 0 ≤ 2*(m+1 : ℝ)-1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  constructor
  · positivity
  · calc
      _ ≤ (2*(m+1 : ℝ))^3 := pow_le_pow_left₀ hm (by linarith) 3
      _ = _ := by ring

theorem weightedTail_bound (w : ℕ → ℝ)
    (hw : ∀ m, 0 ≤ w m ∧ w m ≤ 8*(m+1 : ℝ)^3)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/1458) :
    Summable (fun m => w m*(729*p)^(m+1)) ∧
      (∑' m, w m*(729*p)^(m+1)) ≤
        (729*(∑' m, rejectionMajorant m))*p := by
  have hq : 0 ≤ 729*p := by positivity
  have hq' : 729*p ≤ (1/2 : ℝ) := by linarith
  have hmajor : ∀ m, w m*(729*p)^(m+1) ≤ (729*p)*rejectionMajorant m := by
    intro m
    calc
      _ = (729*p)*(w m*(729*p)^m) := by rw [pow_succ]; ring
      _ ≤ (729*p)*(8*(m+1 : ℝ)^3*(1/2 : ℝ)^m) := by
        apply mul_le_mul_of_nonneg_left _ hq
        exact mul_le_mul (hw m).2 (pow_le_pow_left₀ hq hq' m)
          (pow_nonneg hq m) (by positivity)
      _ = _ := rfl
  have hs := rejectionMajorant_summable.mul_left (729*p)
  have ht : Summable (fun m => w m*(729*p)^(m+1)) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (hw m).1 (pow_nonneg hq _)) hmajor hs
  refine ⟨ht, ?_⟩
  calc
    _ ≤ ∑' m, (729*p)*rejectionMajorant m := ht.tsum_le_tsum hmajor hs
    _ = _ := by rw [tsum_mul_left]; ring

theorem linear_geometric_bound (m : ℕ) :
    (m+1 : ℝ)*(1/2 : ℝ)^m ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hm : (m+2 : ℝ) ≤ 2*(m+1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    calc
      _ = (m+2 : ℝ)*((1/2 : ℝ)^m*(1/2)) := by
        simp only [Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      _ ≤ (2*(m+1 : ℝ))*((1/2 : ℝ)^m*(1/2)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (m+1 : ℝ)*(1/2 : ℝ)^m := by ring
      _ ≤ 1 := ih

theorem windingSizeTail_bound (K : ℕ) (hK : 20 ≤ K)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/1458) :
    3*(K : ℝ)*(729*p)^(K/20) ≤ 87480*p := by
  have hn : 1 ≤ K/20 := by omega
  have hKn : K ≤ 40*(K/20) := by
    have h := Nat.lt_mul_div_succ K (by norm_num : 0 < 20)
    omega
  have hKr : (K : ℝ) ≤ 40*(K/20 : ℕ) := by exact_mod_cast hKn
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have heq : K/20 = m+1 := by omega
  have hgeom := linear_geometric_bound m
  have hq : 0 ≤ 729*p := by positivity
  have hq' : 729*p ≤ (1/2 : ℝ) := by linarith
  have hpow := pow_le_pow_left₀ hq hq' m
  rw [heq] at hKr ⊢
  simp only [Nat.cast_add, Nat.cast_one] at hKr
  calc
    _ = (3*(K : ℝ)*(729*p)^m)*(729*p) := by rw [pow_succ]; ring
    _ ≤ (3*(40*(m+1 : ℝ))*(1/2 : ℝ)^m)*(729*p) := by
      apply mul_le_mul_of_nonneg_right _ hq
      exact mul_le_mul (by nlinarith [hKr]) hpow (pow_nonneg hq _) (by positivity)
    _ ≤ 120*(729*p) := by nlinarith [mul_nonneg hq (sub_nonneg.mpr hgeom)]
    _ = _ := by ring

def rejectionConstant : ℝ := 729*(120+24*(∑' m, rejectionMajorant m))

theorem rejectionConstant_nonneg : 0 ≤ rejectionConstant := by
  have hs : 0 ≤ ∑' m, rejectionMajorant m := tsum_nonneg rejectionMajorant_nonneg
  unfold rejectionConstant
  positivity

theorem RejectionNumericalStatement_holds : SFLean.Full.Routes.RejectionNumericalStatement := by
  refine ⟨rejectionConstant, rejectionConstant_nonneg, ?_⟩
  intro p hp hp'
  have hs : 0 ≤ ∑' m, rejectionMajorant m := tsum_nonneg rejectionMajorant_nonneg
  have h2 := weightedTail_bound (fun m => (m+1 : ℝ)^2) squareWeight_bound p hp hp'
  have h3 := weightedTail_bound (fun m => (2*(m+1 : ℝ)-1)^3) fillWeight_bound p hp hp'
  refine ⟨?_, h2.1, h3.1, ?_, ?_⟩
  · intro K hK
    exact (windingSizeTail_bound K hK p hp hp').trans (by
      unfold rejectionConstant
      nlinarith [mul_nonneg hs hp])
  · exact h2.2.trans (by unfold rejectionConstant; nlinarith [mul_nonneg hs hp])
  · exact h3.2.trans (by unfold rejectionConstant; nlinarith [mul_nonneg hs hp])

end SFLean.Full.W.RTW085
