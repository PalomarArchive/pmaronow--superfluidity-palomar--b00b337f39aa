module

public import SFLean.Full.Contrib.ACAL.Profiles
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Topology BigOperators
namespace SFLean.Full.W.ACAL25
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

theorem lipschitz_const_mul {E : Type*} [PseudoMetricSpace E] {f : E → ℝ}
    {K : ℝ≥0} (a : ℝ) (hf : LipschitzWith K f) :
    LipschitzWith (‖a‖₊*K) (fun x => a*f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hf.dist_le_mul x y
  simp only [Real.dist_eq] at h ⊢
  rw [← mul_sub, abs_mul]
  simpa only [NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, mul_assoc] using
    mul_le_mul_of_nonneg_left h (abs_nonneg a)

theorem lipschitz_finset_sum {E ι : Type*} [PseudoMetricSpace E]
    (A : Finset ι) (f : ι → E → ℝ) (K : ι → ℝ≥0)
    (hl : ∀ i ∈ A, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i ∈ A, K i) (fun x => ∑ i ∈ A, f i x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hl i (Finset.mem_insert_self _ _)).add (ih fun j hj => hl j (Finset.mem_insert_of_mem hj))

theorem coordinate_fderiv_bound (f : Point → ℝ) (K : ℝ≥0)
    (hf : LipschitzWith K f) (x : Point) (c : Fin 3) :
    ‖fderiv ℝ f x (Pi.single c 1)‖ ≤ K := by
  have h := (fderiv ℝ f x).le_opNorm (Pi.single c (1 : ℝ))
  have hb := norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x)
  have h' : ‖fderiv ℝ f x (Pi.single c 1)‖ ≤ ‖fderiv ℝ f x‖ := by
    simpa only [Pi.norm_single, norm_one, mul_one] using h
  exact h'.trans hb

theorem disjoint_sum_eq {ι : Type*} (A : Finset ι) (f : ι → ℝ)
    (hd : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → f v = 0 ∨ f w = 0)
    {v : ι} (hv : v ∈ A) (hf : f v ≠ 0) : ∑ w ∈ A, f w = f v := by
  classical
  apply Finset.sum_eq_single v
  · intro w hw hwv
    exact (hd v hv w hw hwv.symm).resolve_left hf
  · exact fun h => (h hv).elim

theorem disjoint_sum_mem {ι : Type*} (A : Finset ι) (f : ι → ℝ)
    (hn : ∀ v ∈ A, 0 ≤ f v) (hb : ∀ v ∈ A, f v ≤ 1)
    (hd : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → f v = 0 ∨ f w = 0) :
    0 ≤ ∑ v ∈ A, f v ∧ ∑ v ∈ A, f v ≤ 1 := by
  classical
  refine ⟨Finset.sum_nonneg hn, ?_⟩
  by_cases h : ∃ v ∈ A, f v ≠ 0
  · obtain ⟨v, hv, hf⟩ := h
    rw [disjoint_sum_eq A f hd hv hf]
    exact hb v hv
  · push Not at h
    simp only [Finset.sum_eq_zero h, zero_le_one]

theorem disjoint_sum_lipschitz {E ι : Type*} [PseudoMetricSpace E]
    (A : Finset ι) (f : ι → E → ℝ) (K : ℝ≥0)
    (hl : ∀ v ∈ A, LipschitzWith K (f v))
    (hn : ∀ v ∈ A, ∀ x, 0 ≤ f v x)
    (hd : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → ∀ x, f v x = 0 ∨ f w x = 0) :
    LipschitzWith K (fun x => ∑ v ∈ A, f v x) := by
  classical
  apply LipschitzWith.of_le_add_mul
  intro x y
  by_cases h : ∃ v ∈ A, f v x ≠ 0
  · obtain ⟨v, hv, hf⟩ := h
    rw [disjoint_sum_eq A (fun v => f v x) (fun v hv w hw hne => hd v hv w hw hne x) hv hf]
    have hs := Finset.single_le_sum (fun w hw => hn w hw y) hv
    have ht := (hl v hv).le_add_mul x y
    linarith
  · push Not at h
    rw [Finset.sum_eq_zero h]
    exact add_nonneg (Finset.sum_nonneg fun v hv => hn v hv y) (by positivity)

theorem lipschitz_mul_unit {E : Type*} [PseudoMetricSpace E] {f g : E → ℝ}
    {K L : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) :
    LipschitzWith (K+L) (fun x => f x*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h₁ := hf.dist_le_mul x y
  have h₂ := hg.dist_le_mul x y
  simp only [Real.dist_eq] at h₁ h₂ ⊢
  calc
    |f x*g x-f y*g y| = |f x*(g x-g y)+(f x-f y)*g y| := by congr 1; ring
    _ ≤ |f x| * |g x-g y| + |f x-f y| * |g y| := by
      simpa only [abs_mul] using abs_add_le (f x*(g x-g y)) ((f x-f y)*g y)
    _ ≤ |g x-g y|+|f x-f y| := by
      nlinarith [hfb x, hgb y, abs_nonneg (g x-g y), abs_nonneg (f x-f y)]
    _ ≤ ↑(K+L)*dist x y := by push_cast; linarith

theorem lipschitz_prod_unit {E ι : Type*} [PseudoMetricSpace E]
    (A : Finset ι) (f : ι → E → ℝ) (K : ι → ℝ≥0)
    (hl : ∀ v ∈ A, LipschitzWith (K v) (f v))
    (hb : ∀ v ∈ A, ∀ x, 0 ≤ f v x ∧ f v x ≤ 1) :
    LipschitzWith (∑ v ∈ A, K v) (fun x => ∏ v ∈ A, f v x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert v A hv ih =>
    have hA : ∀ w ∈ A, ∀ x, 0 ≤ f w x ∧ f w x ≤ 1 :=
      fun w hw => hb w (Finset.mem_insert_of_mem hw)
    have hi := ih (fun w hw => hl w (Finset.mem_insert_of_mem hw)) hA
    have hp : ∀ x, |∏ w ∈ A, f w x| ≤ 1 := by
      intro x
      rw [abs_of_nonneg (Finset.prod_nonneg fun w hw => (hA w hw x).1)]
      exact Finset.prod_le_one₀ (fun w hw => (hA w hw x).1) (fun w hw => (hA w hw x).2)
    simpa only [Finset.sum_insert hv, Finset.prod_insert hv] using
      lipschitz_mul_unit (hl v (Finset.mem_insert_self _ _)) hi
        (fun x => by rw [abs_of_nonneg (hb v (Finset.mem_insert_self _ _) x).1];
                     exact (hb v (Finset.mem_insert_self _ _) x).2) hp

end SFLean.Full.W.ACAL25
