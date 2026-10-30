module

public import SFLean.W.RTW082.WindingSize
public import SFLean.W.RTW082.FillDanger
public import SFLean.W.RTW082.ComponentBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

theorem cubic_factor_nonneg (m : ℕ) : 0 ≤ 2*(m+1:ℝ)-1 := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem cubic_tail_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : ℕ => (2*(m+1:ℝ)-1)^3*q^(m+1)) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hs : Summable (fun n : ℕ => (n:ℝ)^3*q^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 3 hnorm
  have hshift : Summable (fun m : ℕ => (m+1:ℝ)^3*q^(m+1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^3*q^n) 1).2 hs
  apply Summable.of_nonneg_of_le
    (fun m => mul_nonneg (pow_nonneg (cubic_factor_nonneg m) _) (pow_nonneg hq0 _)) _ (hshift.mul_left 8)
  intro m
  have hpoly : (2*(m+1:ℝ)-1)^3 ≤ 8*(m+1:ℝ)^3 := by
    calc
      _ ≤ (2*(m+1:ℝ))^3 := pow_le_pow_left₀ (cubic_factor_nonneg m) (by linarith) 3
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right hpoly (pow_nonneg hq0 _)).trans_eq (by ring)

theorem winding_fill_tail (K : ℕ) (hK : 20 ≤ K) (ω : WindingSeed K)
    (ν : Measure (Cell K → Bool)) (p : ℝ) (hp : 0 ≤ p) (hsmall : p ≤ 1/1458)
    (hrare : fieldRare ν p) :
    ν {B | windingSizeOK K {y | B y = true} (winding K ω) ∧
      ¬ windingFillOK K {y | B y = true} (winding K ω) (windingBase K ω 0)} ≤
      ENNReal.ofReal (∑' m : ℕ, (2*(m+1:ℝ)-1)^3*(729*p)^(m+1)) := by
  let a := project K (windingBase K ω 0)
  let E : ℕ → Set (Cell K → Bool) := fun n =>
    ⋃ y ∈ projectedBox n a, {B | B y = true ∧ atLeast (n+1) (component 1 {z | B z = true} y)}
  have hsub : {B : Cell K → Bool | windingSizeOK K {y | B y = true} (winding K ω) ∧
      ¬ windingFillOK K {y | B y = true} (winding K ω) (windingBase K ω 0)} ⊆ ⋃ n, E n := by
    intro B hB
    obtain ⟨n, y, hy, hbad, hsize⟩ := fill_danger K hK {z | B z = true}
      (winding K ω) (windingBase K ω 0) hB.1 hB.2
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr
      ⟨y, Set.mem_iUnion.mpr ⟨hy, hbad, hsize⟩⟩⟩
  have htail (n : ℕ) : ν (E n) ≤
      ENNReal.ofReal ((2*(n+1:ℝ)-1)^3*(729*p)^(n+1)) := by
    calc
      _ ≤ ∑ y ∈ projectedBox n a, ν {B | B y = true ∧
        atLeast (n+1) (component 1 {z | B z = true} y)} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _y ∈ projectedBox n a, ENNReal.ofReal ((729*p)^(n+1)) :=
        Finset.sum_le_sum fun y _ => rooted_tail_one K (n+1) y ν p (by omega) hp hrare
      _ = ENNReal.ofReal (((projectedBox n a).card:ℝ)*(729*p)^(n+1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((((2*n+1)^3:ℕ):ℝ)*(729*p)^(n+1)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast projectedBox_card n a)
          (pow_nonneg (by positivity) _)
      _ = _ := by congr 1; push_cast; ring
  calc
    _ ≤ ν (⋃ n, E n) := measure_mono hsub
    _ ≤ ∑' n : ℕ, ν (E n) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((2*(n+1:ℝ)-1)^3*(729*p)^(n+1)) :=
      ENNReal.tsum_le_tsum htail
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (pow_nonneg (cubic_factor_nonneg n) _) (pow_nonneg (by positivity) _))
      (cubic_tail_summable (by positivity) (by linarith))).symm

theorem WindingRejectTailStatement_holds : SFLean.Full.Routes.WindingRejectTailStatement := by
  intro K hK ω ν p _ hp hsmall hrare
  apply (winding_reject_split K hK ω ν p hp hrare).trans
  apply (add_le_add le_rfl (winding_fill_tail K hK ω ν p hp hsmall hrare)).trans
  exact (ENNReal.ofReal_add (by positivity) (tsum_nonneg fun n =>
    mul_nonneg (pow_nonneg (cubic_factor_nonneg n) _) (pow_nonneg (by positivity) _))).ge

end SFLean.Full.W.RTW082
