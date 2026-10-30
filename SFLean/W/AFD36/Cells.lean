module

public import SFLean.W.AFD36.Weighted
public import OAI.Analysis.HardSphere.Geometry.PointFin

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD36
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem circle_remainder (L : OAI.HardSphere.Length) {K : ℕ}
    (hL : L.val = (K : ℝ)) (n : ℤ) :
    (((n % (K : ℤ) : ℤ) : ℝ) : AddCircle L.val) = ((n : ℝ) : AddCircle L.val) := by
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub]
  apply (AddCircle.coe_eq_zero_iff L.val).mpr
  refine ⟨-(n / (K : ℤ)), ?_⟩
  rw [zsmul_eq_mul, hL]
  have h : ((n % (K : ℤ) : ℤ) : ℝ) + (K : ℝ) * ((n / (K : ℤ) : ℤ) : ℝ) = n := by
    exact_mod_cast Int.emod_add_mul_ediv n (K : ℤ)
  push_cast
  linarith

theorem distance_cellIndex_le_one (L : OAI.HardSphere.Length) {K : ℕ}
    (hL : L.val = (K : ℝ)) (x : Point) :
    distance (.torus L) x (sitePoint (cellIndex (.torus L) x)) ≤ 1 := by
  change Real.sqrt (∑ c : Fin 3,
    dist (x c : AddCircle L.val)
      (((⌊x c + 1/2⌋ % ⌊L.val⌋ : ℤ) : ℝ) : AddCircle L.val)^2) ≤ 1
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  calc
    _ ≤ ∑ _c : Fin 3, (1/2 : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro c hc
      have hf : ⌊L.val⌋ = (K : ℤ) := by rw [hL, Int.floor_natCast]
      rw [hf, circle_remainder L hL]
      calc
        _ ≤ (x c - (⌊x c + 1/2⌋ : ℝ))^2 :=
          OAI.HardSphere.addCircle_dist_coe_sq_le L _ _
        _ ≤ (1/2 : ℝ)^2 := by
          have hn : |x c - (⌊x c + 1/2⌋ : ℝ)| ≤ (1/2 : ℝ) := by
            apply abs_le.mpr
            constructor
            · linarith [Int.floor_le (x c + 1/2)]
            · linarith [Int.lt_floor_add_one (x c + 1/2)]
          simpa only [sq_abs] using
            (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)).mpr hn
    _ ≤ _ := by norm_num

theorem cellTotal_eq_labels {j : ℕ} (g : Geometry) (A : Finset Site) (X : Config j) :
    cellTotal g A X = ∑ i : Fin j, if cellIndex g (X i) ∈ A then (1 : ℝ) else 0 := by
  unfold cellTotal
  simp_rw [THW045.cellCount_eq_sum_ite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [eq_comm]

theorem cellTotal_le_weightedCount {j : ℕ} (L : OAI.HardSphere.Length) {K : ℕ}
    (hL : L.val = (K : ℝ)) (A : Finset Site) (X : Config j) :
    cellTotal (.torus L) A X ≤ Real.exp 1 * weightedCount (.torus L) A X := by
  by_cases hA : A = ∅
  · simp [hA, cellTotal, weightedCount]
  rw [cellTotal_eq_labels, weightedCount, ite_eq_right hA, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs with hm
  · rw [← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    have hd := (distanceTo_le (.torus L) A (X i) hm).trans
      (distance_cellIndex_le_one L hL (X i))
    linarith
  · positivity

end SFLean.Full.W.AFD36
