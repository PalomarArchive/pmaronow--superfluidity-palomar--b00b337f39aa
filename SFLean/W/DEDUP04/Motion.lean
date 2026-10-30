module

public import SFLean.W.DEDUP04.Projection
public import SFLean.W.F2TA001.Calculus

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology NNReal

namespace SFLean.Full.W.DEDUP04
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

theorem euclidean_distance_le (x z : Point) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 z) ≤
      3 * ‖x-z‖ := by
  have hc (c : Fin 3) : (x c-z c)^2 ≤ ‖x-z‖^2 := by
    have h := norm_le_pi_norm (x-z) c
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h
  have hs := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Fin 3))) => hc c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num only [Nat.cast_ofNat] at hs
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · simp only [Real.norm_eq_abs, sq_abs]
    change (∑ c : Fin 3, (x c-z c)^2) ≤ (3*‖x-z‖)^2
    nlinarith [sq_nonneg ‖x-z‖]

theorem distance_variation (g : Geometry) (y x z : Point) :
    |distance g y x-distance g y z| ≤ 3 * ‖x-z‖ := by
  have h : |distance g y x-distance g y z| ≤ distance g x z := by
    cases g with
    | torus L =>
      simpa only [SFLean.Full.W.F2TA001.torusPoint_distance, dist_comm] using
        abs_dist_sub_le (SFLean.Full.W.F2TA001.torusPoint L x)
          (SFLean.Full.W.F2TA001.torusPoint L z) (SFLean.Full.W.F2TA001.torusPoint L y)
    | container U =>
      simpa only [SFLean.Full.W.F2TA001.container_distance, dist_comm] using
        abs_dist_sub_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))
          (WithLp.toLp 2 z) (WithLp.toLp 2 y)
  exact h.trans ((SFLean.Full.W.F2TA001.distance_le_euclidean g x z).trans
    (euclidean_distance_le x z))

theorem cutoff_lipschitz {r : ℝ} (hr : 0 < r) :
    LipschitzWith ⟨2/r, by positivity⟩ (insertionCutoff r) := by
  have ha : LipschitzWith ⟨2/r, by positivity⟩
      (fun d : ℝ => (d-11*r/10)/(9*r/10)) := by
    apply LipschitzWith.of_dist_le_mul
    intro d e
    change |(d-11*r/10)/(9*r/10)-(e-11*r/10)/(9*r/10)| ≤ (2/r)*|d-e|
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (by positivity : 0 < 9*r/10)]
    have h : (9*r/10)⁻¹ ≤ 2/r := by
      rw [← one_div, div_le_iff₀ (by positivity : 0 < 9*r/10)]
      have he : (2/r)*(9*r/10) = 9/5 := by field_simp [ne_of_gt hr]; ring
      rw [he]
      norm_num
    exact (by simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_right h (abs_nonneg (d-e)))
  exact (ha.const_min 1).const_max 0

theorem finite_minimum_lipschitz {ι E : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace E] {K : ℝ≥0} {f : ι → E → ℝ}
    (hf : ∀ i, LipschitzWith K (f i)) :
    LipschitzWith K (fun x => (Finset.univ : Finset ι).inf' Finset.univ_nonempty
      (fun i => f i x)) := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro x z
  rw [Real.dist_eq]
  have hle (x z : E) :
      (Finset.univ : Finset ι).inf' Finset.univ_nonempty (fun i => f i x) -
      (Finset.univ : Finset ι).inf' Finset.univ_nonempty (fun i => f i z) ≤ K * dist x z := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => f i z)
    have hm := Finset.inf'_le (fun i => f i x) hi
    have hd := (hf i).dist_le_mul x z
    rw [Real.dist_eq] at hd
    rw [he]
    exact (sub_le_sub_right hm _).trans ((le_abs_self _).trans hd)
  exact abs_le.mpr ⟨by have h := hle z x; rw [dist_comm] at h; linarith, hle x z⟩

theorem minimum_lipschitz {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r) (y : Point) :
    LipschitzWith ⟨6/r, by positivity⟩ (fun X : Config j => minimumCutoff g r X y) := by
  simp_rw [minimumCutoff_eq_inf']
  apply finite_minimum_lipschitz
  intro i
  cases i with
  | none =>
    change LipschitzWith _ (fun _ : Config j => (1 : ℝ))
    apply LipschitzWith.of_dist_le_mul
    intro X Z
    simp only [dist_self]
    change 0 ≤ (6/r)*dist X Z
    positivity
  | some i =>
    apply LipschitzWith.of_dist_le_mul
    intro X Z
    have hc := (cutoff_lipschitz hr).dist_le_mul (distance g y (X i)) (distance g y (Z i))
    have hd := distance_variation g y (X i) (Z i)
    have hp := norm_le_pi_norm (X-Z) i
    rw [Real.dist_eq] at hc
    rw [Real.dist_eq] at hc
    change |insertionCutoff r (distance g y (X i))-insertionCutoff r (distance g y (Z i))| ≤
      (6/r)*dist X Z
    calc
      _ ≤ (2/r) * |distance g y (X i)-distance g y (Z i)| := hc
      _ ≤ (2/r) * (3*‖X-Z‖) := mul_le_mul_of_nonneg_left
        (hd.trans (mul_le_mul_of_nonneg_left hp (by norm_num))) (by positivity)
      _ = _ := by rw [dist_eq_norm]; ring

theorem raw_old_lipschitz {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (w : Orbital) (y : Point) :
    LipschitzWith (Real.nnabs (w.value y) * ⟨6/r, by positivity⟩)
      (fun X : Config j => rawOrbital g r w X y) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Z
  have hm := (minimum_lipschitz (j := j) g hr y).dist_le_mul X Z
  change |minimumCutoff g r X y-minimumCutoff g r Z y| ≤ (6/r)*dist X Z at hm
  change |w.value y * minimumCutoff g r X y-w.value y * minimumCutoff g r Z y| ≤
    (|w.value y| * (6/r))*dist X Z
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans_eq (by ring)

theorem raw_square_old_lipschitz {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (w : Orbital) (y : Point) :
    LipschitzWith (Real.nnabs ((12/r)*w.value y^2))
      (fun X : Config j => rawOrbital g r w X y^2) := by
  have hb (X : Config j) : |rawOrbital g r w X y| ≤ Real.nnabs (w.value y) := by
    rw [rawOrbital_eq_mul_minimumCutoff, abs_mul,
      abs_of_nonneg (minimumCutoff_nonneg g r X y)]
    exact mul_le_of_le_one_right (abs_nonneg _) (minimumCutoff_le_one g r X y)
  have h := SFLean.Full.W.F2TA001.bounded_square_lipschitz (raw_old_lipschitz g hr w y) hb
  convert h using 1
  apply NNReal.coe_injective
  change |(12/r)*w.value y^2| = (|w.value y| + |w.value y|) * (|w.value y| * (6/r))
  rw [abs_of_nonneg (by positivity : 0 ≤ (12/r)*w.value y^2)]
  rw [show (|w.value y| + |w.value y|) * (|w.value y| * (6/r)) =
    (12/r)*|w.value y|^2 by ring, sq_abs]

end SFLean.Full.W.DEDUP04
