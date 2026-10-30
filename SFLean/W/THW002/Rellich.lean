module

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from SlowEquilibration/GenericRellich.lean in the all-lean donor.
-- Its cube proof derives from openai/math at
-- fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.
-- Changes: namespace relocation and explicit Lebesgue laws.
public import SFLean.W.THW002.Cells

@[expose] public section

noncomputable section
open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology
namespace SFLean.Full.W.THW002
open SFLean.Full.Thermal.Energy

variable {d : ℕ} [NeZero d]

def realCubeCellMean (W : (Fin d → ℝ) → ℝ) (n : ℕ) (k : Fin d → Fin n) : ℝ :=
  (∫ x in realCubeCell n k, W x ∂(flatLaw d))/(2/(n:ℝ))^d

omit [NeZero d] in
lemma realCubeCell_poincare {n : ℕ} (hn : 0 < n) (k : Fin d → Fin n)
    (W : (Fin d → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) :
    (∫ x in realCubeCell n k, (W x-realCubeCellMean W n k)^2 ∂(flatLaw d)) ≤
      (4/(n:ℝ)^2)*(∫ x in realCubeCell n k, ∑ i, (coordPartial W x i)^2 ∂(flatLaw d)) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have h := real_scaledCube_poincare d (corrugationCubeCenter (fun _ ↦ -1) 2 n k)
    (div_pos zero_lt_one hnR) W hW
  simpa only [realCubeCell,realCubeCellMean,mul_one_div,div_pow,one_pow,mul_one_div] using h

theorem realCubeCell_total_error {n : ℕ} (hn : 0 < n)
    (W : (Fin d → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) :
    (∑ k : Fin d → Fin n, ∫ x in realCubeCell n k, (W x-realCubeCellMean W n k)^2 ∂(flatLaw d)) ≤
      (4/(n:ℝ)^2)*(∫ x in realFinCube d, ∑ i, (coordPartial W x i)^2 ∂(flatLaw d)) := by
  have h := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin d → Fin n))) ↦
    realCubeCell_poincare hn k W hW)
  rw [← Finset.mul_sum,← realCubeCell_integral_sum hn] at h
  · exact h
  · exact realFinCube_integrable d _
      (continuous_finsetSum _ (fun i _ ↦ (real_coordPartial_smooth W hW i).continuous.pow 2))

omit [NeZero d] in
lemma realCubeCell_mean_square_le {n : ℕ} (hn : 0 < n) (k : Fin d → Fin n)
    (W : (Fin d → ℝ) → ℝ) (hW : Continuous W) :
    (2/(n:ℝ))^d*(realCubeCellMean W n k)^2 ≤ ∫ x in realCubeCell n k, W x^2 ∂(flatLaw d) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  let : IsFiniteMeasure ((flatLaw d).restrict (realCubeCell n k)) :=
    isFiniteMeasure_restrict.mpr (realCubeCell_isCompact n k).measure_ne_top
  have h := real_mean_square_contraction ((flatLaw d).restrict (realCubeCell n k))
    (by rw [realCubeCell_mass hn]; positivity) W
    (hW.continuousOn.integrableOn_compact (realCubeCell_isCompact n k))
    ((hW.pow 2).continuousOn.integrableOn_compact (realCubeCell_isCompact n k))
  simpa only [realCubeCell_mass hn,realCubeCellMean] using h

omit [NeZero d] in
lemma realCubeCell_mean_bound {n : ℕ} (hn : 0 < n) (k : Fin d → Fin n)
    (W : (Fin d → ℝ) → ℝ) (hW : Continuous W) {C : ℝ} (hC : 0 ≤ C)
    (hbound : (∫ x in realFinCube d, W x^2 ∂(flatLaw d)) ≤ C) :
    |realCubeCellMean W n k| ≤ C/(2/(n:ℝ))^d+1 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hm : 0 < (2/(n:ℝ))^d := by positivity
  have hi := setIntegral_mono_set (realFinCube_integrable d _ (hW.pow 2))
    (Filter.Eventually.of_forall (fun x ↦ sq_nonneg (W x)))
    (realCubeCell_subset hn k).eventuallyLE
  have hs := (realCubeCell_mean_square_le hn k W hW).trans (hi.trans hbound)
  have hs' : (realCubeCellMean W n k)^2 ≤ C/(2/(n:ℝ))^d := by
    apply (le_div_iff₀ hm).mpr
    simpa only [mul_comm] using hs
  have hv : 0 ≤ C/(2/(n:ℝ))^d := div_nonneg hC hm.le
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (realCubeCellMean W n k-1),sq_nonneg (realCubeCellMean W n k+1)]

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealCubeCellDistance.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
omit [NeZero d] in
lemma realCubeCellMean_sub (n : ℕ) (k : Fin d → Fin n)
    (W V : (Fin d → ℝ) → ℝ) (hW : Continuous W) (hV : Continuous V) :
    realCubeCellMean (fun x ↦ W x-V x) n k = realCubeCellMean W n k-realCubeCellMean V n k := by
  unfold realCubeCellMean
  rw [integral_sub (hW.continuousOn.integrableOn_compact (realCubeCell_isCompact n k))
    (hV.continuousOn.integrableOn_compact (realCubeCell_isCompact n k)),sub_div]

theorem realCubeCell_square_decomposition {n : ℕ} (hn : 0 < n)
    (W : (Fin d → ℝ) → ℝ) (hW : Continuous W) :
    (∫ x in realFinCube d, W x^2 ∂(flatLaw d)) =
      (∑ k : Fin d → Fin n, ∫ x in realCubeCell n k, (W x-realCubeCellMean W n k)^2 ∂(flatLaw d))+
      ∑ k : Fin d → Fin n, (2/(n:ℝ))^d*(realCubeCellMean W n k)^2 := by
  rw [realCubeCell_integral_sum hn (fun x ↦ W x^2) (realFinCube_integrable d _ (hW.pow 2)),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  let : IsFiniteMeasure ((flatLaw d).restrict (realCubeCell n k)) :=
    isFiniteMeasure_restrict.mpr (realCubeCell_isCompact n k).measure_ne_top
  have h := real_mean_square_decomposition ((flatLaw d).restrict (realCubeCell n k))
    (by rw [realCubeCell_mass hn]; positivity) W
    (hW.continuousOn.integrableOn_compact (realCubeCell_isCompact n k))
    ((hW.pow 2).continuousOn.integrableOn_compact (realCubeCell_isCompact n k)) 0
  simpa only [sub_zero,realCubeCell_mass hn,realCubeCellMean] using h

theorem realCubeCell_square_bound {n : ℕ} (hn : 0 < n)
    (W : (Fin d → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) :
    (∫ x in realFinCube d, W x^2 ∂(flatLaw d)) ≤
      (4/(n:ℝ)^2)*(∫ x in realFinCube d, ∑ i, (coordPartial W x i)^2 ∂(flatLaw d))+
      ∑ k : Fin d → Fin n, (2/(n:ℝ))^d*(realCubeCellMean W n k)^2 := by
  rw [realCubeCell_square_decomposition hn W hW.continuous]
  exact add_le_add (realCubeCell_total_error hn W hW) le_rfl

omit [NeZero d] in
lemma real_cube_energy_sub (W V : (Fin d → ℝ) → ℝ)
    (hW : ContDiff ℝ ∞ W) (hV : ContDiff ℝ ∞ V) :
    (∫ x in realFinCube d, ∑ i, (coordPartial (fun y ↦ W y-V y) x i)^2 ∂(flatLaw d)) ≤
      2*((∫ x in realFinCube d, ∑ i, (coordPartial W x i)^2 ∂(flatLaw d))+
        (∫ x in realFinCube d, ∑ i, (coordPartial V x i)^2 ∂(flatLaw d))) := by
  have hp (x : (Fin d → ℝ)) (i : Fin d) :
      coordPartial (fun y ↦ W y-V y) x i = coordPartial W x i-coordPartial V x i := by
    simp only [coordPartial,fderiv_fun_sub (hW.differentiable (by simp) x)
      (hV.differentiable (by simp) x),_root_.sub_apply]
  have hc (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) :
      Continuous (fun x ↦ ∑ i, (coordPartial F x i)^2) :=
    continuous_finsetSum _ (fun i _ ↦ (real_coordPartial_smooth F hF i).continuous.pow 2)
  have hpt (x : (Fin d → ℝ)) : (∑ i, (coordPartial (fun y ↦ W y-V y) x i)^2) ≤
      2*((∑ i, (coordPartial W x i)^2)+(∑ i, (coordPartial V x i)^2)) := by
    simp_rw [hp]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (coordPartial W x i+coordPartial V x i)]
  have h := setIntegral_mono_on (μ := flatLaw d)
    (realFinCube_integrable d _ (hc _ (hW.sub hV)))
    (realFinCube_integrable d _ (((hc W hW).add (hc V hV)).const_mul 2))
    (realFinCube_isCompact d).measurableSet (fun x _ ↦ hpt x)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (realFinCube_integrable d _ (hc W hW))
    (realFinCube_integrable d _ (hc V hV))] at h
  exact h

theorem realCubeCell_distance_bound {n : ℕ} (hn : 0 < n)
    (W V : (Fin d → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) (hV : ContDiff ℝ ∞ V) :
    (∫ x in realFinCube d, (W x-V x)^2 ∂(flatLaw d)) ≤
      (8/(n:ℝ)^2)*((∫ x in realFinCube d, ∑ i, (coordPartial W x i)^2 ∂(flatLaw d))+
        (∫ x in realFinCube d, ∑ i, (coordPartial V x i)^2 ∂(flatLaw d)))+
      ∑ k : Fin d → Fin n, (2/(n:ℝ))^d*(realCubeCellMean W n k-realCubeCellMean V n k)^2 := by
  have h := realCubeCell_square_bound hn (fun x ↦ W x-V x) (hW.sub hV)
  simp_rw [realCubeCellMean_sub n _ W V hW.continuous hV.continuous] at h
  have he := mul_le_mul_of_nonneg_left (real_cube_energy_sub W V hW hV)
    (show 0 ≤ 4/(n:ℝ)^2 by positivity)
  have ht := h.trans (add_le_add he le_rfl)
  rw [← mul_assoc (4/(n:ℝ)^2) 2,show (4/(n:ℝ)^2)*2=8/(n:ℝ)^2 by ring] at ht
  exact ht

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealCubeEnergyCompactness.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
theorem real_countable_cube_energy_subsequence {P : Type*} [Countable P]
    (W : P → ℕ → (Fin d → ℝ) → ℝ)
    (hW : ∀ p j, ContDiff ℝ ∞ (W p j)) (C : P → ℝ) (hC : ∀ p, 0 < C p)
    (hbound : ∀ p j, (∫ x in realFinCube d, (W p j x)^2 ∂(flatLaw d))+
      (∫ x in realFinCube d, ∑ i, (coordPartial (W p j) x i)^2 ∂(flatLaw d)) ≤ C p) :
    ∃ nu : ℕ → ℕ, StrictMono nu ∧ ∀ p, ∀ eps > 0, ∃ N : ℕ,
      ∀ i ≥ N, ∀ j ≥ N, (∫ x in realFinCube d, (W p (nu i) x-W p (nu j) x)^2 ∂(flatLaw d)) < eps := by
  have hs (p : P) (j : ℕ) : (∫ x in realFinCube d, (W p j x)^2 ∂(flatLaw d)) ≤ C p :=
    (le_add_of_nonneg_right (integral_nonneg (fun x ↦ Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)))).trans (hbound p j)
  have he (p : P) (j : ℕ) : (∫ x in realFinCube d, ∑ i, (coordPartial (W p j) x i)^2 ∂(flatLaw d)) ≤ C p :=
    (le_add_of_nonneg_left (integral_nonneg (fun x ↦ sq_nonneg (W p j x)))).trans (hbound p j)
  let localIndex := P × ((n : ℕ) × (Fin d → Fin (n+1)))
  let a : ℕ → localIndex → ℝ := fun j k ↦ realCubeCellMean (W k.1 j) (k.2.1+1) k.2.2
  let B : localIndex → ℝ := fun k ↦ C k.1/(2/((k.2.1+1:ℕ):ℝ))^d+1
  have hb (j : ℕ) (k : localIndex) : |a j k| ≤ B k :=
    realCubeCell_mean_bound (Nat.succ_pos k.2.1) k.2.2 (W k.1 j) (hW k.1 j).continuous (hC k.1).le (hs k.1 j)
  obtain ⟨f,nu,hnu,ht⟩ := real_countable_bounded_subsequence a B hb
  refine ⟨nu,hnu,?_⟩
  intro p eps heps
  obtain ⟨m,hm⟩ := exists_nat_gt (32*C p/eps)
  have hnR : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m))
  have hn0 : (0:ℝ) < ((m+1:ℕ):ℝ) := zero_lt_one.trans_le hnR
  have hsize : 16*C p/((m+1:ℕ):ℝ)^2 < eps/2 := by
    have hbig : 32*C p/eps < ((m+1:ℕ):ℝ) := hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    have hh := (div_lt_iff₀ heps).mp hbig
    have hsquare : ((m+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ)^2 := by nlinarith
    apply (div_lt_iff₀ (sq_pos_of_pos hn0)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsquare heps.le]
  obtain ⟨N,hN⟩ := real_finite_weighted_cauchy
    (fun (j : ℕ) (k : Fin d → Fin (m+1)) ↦ realCubeCellMean (W p (nu j)) (m+1) k)
    (fun k ↦ f ⟨p,m,k⟩) (fun _ ↦ (2/((m+1:ℕ):ℝ))^d)
    (fun _ ↦ by positivity) (fun k ↦ ht ⟨p,m,k⟩) (eps/2) (by linarith)
  refine ⟨N,fun i hi j hj ↦ ?_⟩
  have h := realCubeCell_distance_bound (Nat.succ_pos m) (W p (nu i)) (W p (nu j)) (hW p (nu i)) (hW p (nu j))
  have henergy := mul_le_mul_of_nonneg_left (add_le_add (he p (nu i)) (he p (nu j)))
    (show 0 ≤ 8/((m+1:ℕ):ℝ)^2 by positivity)
  have henergy' : (8/((m+1:ℕ):ℝ)^2)*
      ((∫ x in realFinCube d, ∑ k, (coordPartial (W p (nu i)) x k)^2 ∂(flatLaw d))+
        (∫ x in realFinCube d, ∑ k, (coordPartial (W p (nu j)) x k)^2 ∂(flatLaw d))) < eps/2 := by
    apply henergy.trans_lt
    calc
      _ = 16*C p/((m+1:ℕ):ℝ)^2 := by ring
      _ < _ := hsize
  exact h.trans_lt (by linarith [henergy',hN i hi j hj])

theorem real_cube_energy_subsequence (W : ℕ → (Fin d → ℝ) → ℝ)
    (hW : ∀ j, ContDiff ℝ ∞ (W j)) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ j, (∫ x in realFinCube d, (W j x)^2 ∂(flatLaw d))+
      (∫ x in realFinCube d, ∑ i, (coordPartial (W j) x i)^2 ∂(flatLaw d)) ≤ C) :
    ∃ nu : ℕ → ℕ, StrictMono nu ∧ ∀ eps > 0, ∃ N : ℕ,
      ∀ i ≥ N, ∀ j ≥ N, (∫ x in realFinCube d, (W (nu i) x-W (nu j) x)^2 ∂(flatLaw d)) < eps := by
  obtain ⟨nu,hnu,h⟩ := real_countable_cube_energy_subsequence
    (fun _ : Unit ↦ W) (fun _ ↦ hW) (fun _ ↦ C) (fun _ ↦ hC) (fun _ ↦ hbound)
  exact ⟨nu,hnu,h ()⟩

end SFLean.Full.W.THW002
