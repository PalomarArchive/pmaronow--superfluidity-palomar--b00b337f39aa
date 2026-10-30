module

public import SFLean.W.ACAL26.Separation
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.ACAL26
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

lemma sum_square_of_disjoint {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = 0 ∨ f j = 0) :
    (∑ i ∈ s, f i)^2 = ∑ i ∈ s, (f i)^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcross : f a * ∑ i ∈ s, f i = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rcases h a (by simp) i (by simp [hi]) (by intro he; subst i; exact ha hi) with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hh := ih (fun i hi j hj hij => h i (by simp [hi]) j (by simp [hj]) hij)
    nlinarith [hh]

lemma sum_square_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i ∈ s, f i ^ 2 ≤ B)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = 0 ∨ f j = 0) :
    (∑ i ∈ s, f i)^2 ≤ B := by
  by_cases hz : ∀ i ∈ s, f i = 0
  · simpa [Finset.sum_eq_zero hz] using hB
  · push Not at hz
    obtain ⟨i, hi, hfi⟩ := hz
    have he : (∑ j ∈ s, f j) = f i := by
      apply Finset.sum_eq_single i
      · intro j hj hji
        exact (h i hi j hj hji.symm).resolve_left hfi
      · exact fun hn => (hn hi).elim
    rw [he]
    exact hb i hi

def spatialGradient (f : Point → ℝ) (x : Point) : ℝ :=
  ∑ c : Fin 3, ‖fderiv ℝ f x (Pi.single c 1)‖^2

lemma spatialGradient_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Point → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (tsupport (f i)) (tsupport (f j))) (x : Point) :
    spatialGradient (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, spatialGradient (f i) x := by
  have he : fderiv ℝ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, fderiv ℝ (f i) x :=
    fderiv_fun_sum (fun i hi => hf i hi x)
  simp only [spatialGradient, he, sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [Real.norm_eq_abs, sq_abs]
  apply sum_square_of_disjoint
  intro i hi j hj hij
  by_cases hx : x ∈ tsupport (f i)
  · right
    have hxj : x ∉ tsupport (f j) := fun hjx => Set.disjoint_left.mp (hd i hi j hj hij) hx hjx
    have hzero : fderiv ℝ (f j) x = 0 :=
      by
        by_contra hh
        exact hxj (support_fderiv_subset ℝ hh)
    simp [hzero]
  · left
    have hzero : fderiv ℝ (f i) x = 0 :=
      by
        by_contra hh
        exact hx (support_fderiv_subset ℝ hh)
    simp [hzero]

lemma spatialGradient_const_mul (a : ℝ) (f : Point → ℝ) (hf : Differentiable ℝ f) (x : Point) :
    spatialGradient (fun y => a * f y) x = a^2 * spatialGradient f x := by
  simp only [spatialGradient, fderiv_const_mul (hf x), smul_apply, smul_eq_mul,
    norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

lemma tsupport_finset_sum_subset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Point → ℝ) (U : Set Point) (h : ∀ i ∈ s, tsupport (f i) ⊆ U) :
    tsupport (fun y => ∑ i ∈ s, f i y) ⊆ U := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (tsupport_add (f a) (fun y => ∑ i ∈ s, f i y)).trans
        (union_subset (h a (by simp)) (ih (fun i hi => h i (by simp [hi]))))

end SFLean.Full.W.ACAL26
