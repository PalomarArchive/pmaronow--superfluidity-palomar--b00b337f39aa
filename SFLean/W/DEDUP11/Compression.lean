module

public import SFLean.W.MGX030.FiniteTrace
public import SFLean.W.THX001.FormBounds

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

namespace SFLean.Full.W.DEDUP11
open SFLean.Full.Thermal.Energy

def combination {g : Geometry} {j n : ℕ}
    (Q : Submodule ℂ (Jet g j)) (v : Fin n → Q) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] Q where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem combination_coe {g : Geometry} {j n : ℕ}
    (Q : Submodule ℂ (Jet g j)) (v : Fin n → Q)
    (x : EuclideanSpace ℂ (Fin n)) :
    (combination Q v x : Jet g j) = ∑ i, x i • (v i : Jet g j) := by
  change ((∑ i, x i • v i : Q) : Jet g j) = _
  simp only [Submodule.coe_sum, Submodule.coe_smul]

def compressedPair {g : Geometry} {j n : ℕ}
    (Q : Submodule ℂ (Jet g j)) (W : Point → ℝ) (hW : boundedField W)
    (v : Fin n → Q) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun i =>
      ({ toFun := fun u : Q => formPair W (v i : Jet g j) (u : Jet g j)
         map_add' := fun _ _ => SFLean.Full.W.THW005.formPair_add_right hW _ _ _
         map_smul' := fun c _ => SFLean.Full.W.THW005.formPair_smul_right W c _ _ } :
        Q →ₗ[ℂ] ℂ).comp (combination Q v))

theorem pair_combination_left {g : Geometry} {j n : ℕ}
    (Q : Submodule ℂ (Jet g j)) (W : Point → ℝ) (hW : boundedField W)
    (v : Fin n → Q) (x : EuclideanSpace ℂ (Fin n)) (z : Q) :
    formPair W (combination Q v x : Jet g j) (z : Jet g j) =
      ∑ i, conj (x i) * formPair W (v i : Jet g j) (z : Jet g j) := by
  rw [SFLean.Full.W.THX001.formPair_star]
  rw [combination_coe]
  rw [SFLean.Full.W.THW005.formPair_sum_right hW, star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [SFLean.Full.W.THW005.formPair_smul_right, star_mul,
    ← SFLean.Full.W.THX001.formPair_star]
  exact mul_comm _ _

theorem compressedPair_inner {g : Geometry} {j n : ℕ}
    (Q : Submodule ℂ (Jet g j)) (W : Point → ℝ) (hW : boundedField W)
    (v : Fin n → Q) (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℂ x (compressedPair Q W hW v y) =
      formPair W (combination Q v x : Jet g j) (combination Q v y : Jet g j) := by
  rw [pair_combination_left Q W hW]
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change formPair W (v i : Jet g j) (combination Q v y : Jet g j) * conj (x i) = _
  exact mul_comm _ _

theorem compressedPair_symmetric {g : Geometry} {j n : ℕ}
    (Q : Submodule ℂ (Jet g j)) (W : Point → ℝ) (hW : boundedField W)
    (v : Fin n → Q) : (compressedPair Q W hW v).IsSymmetric := by
  intro x y
  rw [← inner_conj_symm, compressedPair_inner, compressedPair_inner,
    SFLean.Full.W.THX001.formPair_star W (combination Q v y : Jet g j) (combination Q v x : Jet g j)]
  simp only [starRingEnd_apply, star_star]

theorem compressedPair_energy {g : Geometry} {j n : ℕ}
    (Q : Submodule ℂ (Jet g j)) (W : Point → ℝ) (hW : boundedField W)
    (v : Fin n → Q) (x : EuclideanSpace ℂ (Fin n)) :
    fieldEnergy W (combination Q v x : Jet g j) =
      (inner ℂ x (compressedPair Q W hW v x)).re := by
  rw [compressedPair_inner, SFLean.Full.W.THW005.formPair_self, Complex.ofReal_re]

theorem combination_scalar_isometry {g : Geometry} {j n : ℕ}
    (Q : Submodule ℂ (Jet g j)) (v : Fin n → Q)
    (hv : Orthonormal ℂ (fun i => (v i : Jet g j).1))
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖(combination Q v x : Jet g j).1‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [combination_coe]
  rw [SFLean.Full.W.THW005.orthonormal_scalar_sum_norm_sq hv]
  exact (PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℂ) x).symm

theorem exp_le_thermal_heat {T a : ℝ} (hT : 0 < T) (e : EReal)
    (he : e ≤ (a : EReal)) :
    ENNReal.ofReal (Real.exp (-a/T)) ≤ heatWeight T e := by
  have h := SFLean.Full.W.MGX030.exp_le_heatWeight T⁻¹ a (inv_nonneg.mpr hT.le) e he
  simpa only [SFLean.Full.Operators.heatWeight, heatWeight, div_eq_mul_inv,
    mul_neg, neg_mul, mul_comm] using h

set_option maxHeartbeats 800000 in
theorem compressed_heat_le {g : Geometry} {j n : ℕ}
    (Q : Submodule ℂ (Jet g j)) (W : Point → ℝ) (hW : boundedField W)
    (v : Fin n → Q) (hv : Orthonormal ℂ (fun r => (v r : Jet g j).1))
    (B : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (a : Fin n → ℝ) (ha : Monotone a)
    (he : ∀ r, compressedPair Q W hW v (B r) = (a r : ℂ) • B r)
    (T : ℝ) (hT : 0 < T) :
    (∑ r, ENNReal.ofReal (Real.exp (-a r/T))) ≤
      ∑' k, heatWeight T (minmaxOn (Q : Set (Jet g j)) (fieldEnergy W) k) := by
  let L := Q.subtype.comp (combination Q v)
  have hL : ∀ x, ‖(L x).1‖ = ‖x‖ := combination_scalar_isometry Q v hv
  calc
    _ ≤ ∑ r : Fin n, heatWeight T
        (minmaxOn (Q : Set (Jet g j)) (fieldEnergy W) r.val) := by
      apply Finset.sum_le_sum
      intro r _
      apply exp_le_thermal_heat hT
      exact SFLean.Full.W.MGX030.minmax_le_finite_compression
        (LinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j)) Q (fieldEnergy W)
        L (fun x => (combination Q v x).property) hL (compressedPair Q W hW v)
        (compressedPair_energy Q W hW v) B a ha he r.val r.isLt
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        heatWeight T (minmaxOn (Q : Set (Jet g j)) (fieldEnergy W) k)) n]
      exact ENNReal.sum_le_tsum (Finset.range n)

end SFLean.Full.W.DEDUP11
