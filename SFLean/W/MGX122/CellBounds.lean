module

public import SFLean.W.OPW020.SmoothCompactness
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology ENNReal BigOperators

namespace SFLean.Full.W.MGX122

open SFLean.Full.W.OPW020

def scaledCell {d : ℕ} (R : ℝ) (n : ℕ) (k : Fin d → Fin n) : Set (Fin d → ℝ) :=
  (fun x => R • x) '' realCubeCell n k

theorem scaledCell_compact {d : ℕ} (R : ℝ) (n : ℕ) (k : Fin d → Fin n) :
    IsCompact (scaledCell R n k) :=
  (realCubeCell_isCompact n k).image (continuous_const_smul R)

theorem scaledCell_integral {d : ℕ} {R : ℝ} (hR : 0 < R) (n : ℕ)
    (k : Fin d → Fin n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin d → ℝ) → E) :
    (∫ x in scaledCell R n k, f x ∂standardLaw _) =
      R ^ d • ∫ x in realCubeCell n k, f (R • x) ∂standardLaw _ := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := R • ContinuousLinearMap.id ℝ _
  have hd (x : Fin d → ℝ) : HasFDerivAt (fun y => R • y) L x := L.hasFDerivAt
  have hi : Injective (fun x : Fin d → ℝ => R • x) :=
    smul_right_injective _ hR.ne'
  have h := integral_image_eq_integral_abs_det_fderiv_smul (standardLaw _)
    (realCubeCell_isCompact n k).measurableSet (fun x _ => (hd x).hasFDerivWithinAt)
    hi.injOn f
  have hdet : |L.det| = R ^ d := by
    simp [L, ContinuousLinearMap.det, LinearMap.det_smul, abs_of_pos hR]
  simpa only [scaledCell, hdet, integral_smul] using h

def cellAverage {d : ℕ} (R : ℝ) (n : ℕ) (k : Fin d → Fin n) :
    Lp ℂ 2 (standardLaw (Fin d → ℝ)) →L[ℂ] ℂ :=
  (R ^ d * (2 / (n : ℝ)) ^ d)⁻¹ •
    innerSL ℂ (indicatorConstLp 2 (scaledCell_compact R n k).measurableSet
      (scaledCell_compact R n k).measure_ne_top (1 : ℂ))

theorem cellAverage_toLp {d : ℕ} (R : ℝ) (n : ℕ) (k : Fin d → Fin n)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (standardLaw _)) :
    cellAverage R n k (hf.toLp f) =
      ((R ^ d * (2 / (n : ℝ)) ^ d)⁻¹ : ℝ) •
        ∫ x in scaledCell R n k, f x ∂standardLaw _ := by
  change ((R ^ d * (2 / (n : ℝ)) ^ d)⁻¹ : ℝ) • inner ℂ _ (hf.toLp f) = _
  rw [L2.inner_indicatorConstLp_one]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae hf.coeFn_toLp)

theorem real_scaled_cell_bound {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : 0 < n) (W : (Fin d → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) :
    (∫ x in realScaledCube d 0 R, W x ^ 2 ∂standardLaw _) ≤
      (4 * R ^ 2 / (n : ℝ) ^ 2) *
        (∫ x in realScaledCube d 0 R, ∑ i, (coordPartial W x i) ^ 2 ∂standardLaw _) +
      R ^ d * ∑ k : Fin d → Fin n, (2 / (n : ℝ)) ^ d *
        ((∫ x in scaledCell R n k, W x ∂standardLaw _) /
          (R ^ d * (2 / (n : ℝ)) ^ d)) ^ 2 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let V := fun x => W (R • x)
  have hV : ContDiff ℝ ∞ V := hW.comp (contDiff_id.const_smul R)
  have havg (k : Fin d → Fin n) : realCubeCellMean V n k =
      (∫ x in scaledCell R n k, W x ∂standardLaw _) /
        (R ^ d * (2 / (n : ℝ)) ^ d) := by
    rw [scaledCell_integral hR]
    dsimp [realCubeCellMean, V]
    field_simp
  have hder (x : Fin d → ℝ) (i : Fin d) :
      coordPartial V x i = R * coordPartial W (R • x) i := by
    simpa only [zero_add] using real_affine_coordPartial d W hW 0 R x i
  have h := mul_le_mul_of_nonneg_left (realCubeCell_square_bound hn V hV)
    (pow_nonneg hR.le d)
  simp_rw [havg, hder, mul_pow, ← Finset.mul_sum] at h
  rw [integral_const_mul] at h
  rw [realScaledCube_integral d 0 hR, realScaledCube_integral d 0 hR]
  simp only [zero_add]
  rw [← Finset.mul_sum]
  dsimp only [V] at h
  convert h using 1 <;> ring

theorem complex_scaled_cell_bound {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : 0 < n) (f : (Fin d → ℝ) → ℂ) (hfd : ContDiff ℝ ∞ f)
    (hfs : support f ⊆ realScaledCube d 0 R) (hf : MemLp f 2 (standardLaw _))
    (hg : ∀ i, MemLp (complexDerivative f i) 2 (standardLaw _)) :
    ‖hf.toLp f‖ ^ 2 ≤ (4 * R ^ 2 / (n : ℝ) ^ 2) *
      (∑ i, ‖(hg i).toLp (complexDerivative f i)‖ ^ 2) +
      R ^ d * ∑ k : Fin d → Fin n, (2 / (n : ℝ)) ^ d *
        ‖cellAverage R n k (hf.toLp f)‖ ^ 2 := by
  let W := fun b x => complexPart b (f x)
  have hW (b : Bool) : ContDiff ℝ ∞ (W b) := (complexPart b).contDiff.comp hfd
  have hi (F : (Fin d → ℝ) → ℝ) (hF : Continuous F) :
      IntegrableOn F (realScaledCube d 0 R) (standardLaw _) :=
    hF.continuousOn.integrableOn_compact (realScaledCube_isCompact d 0 R)
  have hE (b : Bool) : Continuous (fun x => ∑ i, (coordPartial (W b) x i) ^ 2) :=
    continuous_finsetSum _ (fun i _ => (real_coordPartial_smooth _ (hW b) i).continuous.pow 2)
  have havg (b : Bool) (k : Fin d → Fin n) :
      (∫ x in scaledCell R n k, W b x ∂standardLaw _) /
          (R ^ d * (2 / (n : ℝ)) ^ d) =
        complexPart b (cellAverage R n k (hf.toLp f)) := by
    rw [cellAverage_toLp, map_smul]
    rw [← (complexPart b).integral_comp_comm
      (hfd.continuous.continuousOn.integrableOn_compact (scaledCell_compact R n k))]
    simp only [W, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hb (b : Bool) := real_scaled_cell_bound hR hn (W b) (hW b)
  simp_rw [havg] at hb
  have hleft : (∫ x in realScaledCube d 0 R, ‖f x‖ ^ 2 ∂standardLaw _) =
      (∫ x in realScaledCube d 0 R, (W true x) ^ 2 ∂standardLaw _) +
      (∫ x in realScaledCube d 0 R, (W false x) ^ 2 ∂standardLaw _) := by
    simp_rw [complex_norm_sq_parts]
    exact integral_add (hi _ ((hW true).continuous.pow 2))
      (hi _ ((hW false).continuous.pow 2))
  simp only [W, complexPart_derivative _ hfd] at hE
  have henergy : (∫ x in realScaledCube d 0 R, ∑ i, ‖complexDerivative f i x‖ ^ 2
      ∂standardLaw _) =
      (∫ x in realScaledCube d 0 R, ∑ i, (coordPartial (W true) x i) ^ 2 ∂standardLaw _) +
      (∫ x in realScaledCube d 0 R, ∑ i, (coordPartial (W false) x i) ^ 2 ∂standardLaw _) := by
    simp only [W, complexPart_derivative _ hfd]
    simp_rw [complex_norm_sq_parts, Finset.sum_add_distrib]
    exact integral_add (hi _ (hE true)) (hi _ (hE false))
  have hcell : (∑ k : Fin d → Fin n, (2 / (n : ℝ)) ^ d *
      ‖cellAverage R n k (hf.toLp f)‖ ^ 2) =
      (∑ k : Fin d → Fin n, (2 / (n : ℝ)) ^ d *
        (complexPart true (cellAverage R n k (hf.toLp f))) ^ 2) +
      (∑ k : Fin d → Fin n, (2 / (n : ℝ)) ^ d *
        (complexPart false (cellAverage R n k (hf.toLp f))) ^ 2) := by
    simp_rw [complex_norm_sq_parts, mul_add, Finset.sum_add_distrib]
  have hbound : (∫ x in realScaledCube d 0 R, ‖f x‖ ^ 2 ∂standardLaw _) ≤
      (4 * R ^ 2 / (n : ℝ) ^ 2) *
        (∫ x in realScaledCube d 0 R, ∑ i, ‖complexDerivative f i x‖ ^ 2 ∂standardLaw _) +
      R ^ d * ∑ k : Fin d → Fin n, (2 / (n : ℝ)) ^ d *
        ‖cellAverage R n k (hf.toLp f)‖ ^ 2 := by
    rw [hleft, henergy, hcell]
    linarith [hb true, hb false]
  have hnorm : ‖hf.toLp f‖ ^ 2 =
      ∫ x in realScaledCube d 0 R, ‖f x‖ ^ 2 ∂standardLaw _ := by
    rw [norm_sq_toLp]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : f x = 0 := notMem_support.mp (fun hx' => hx (hfs hx'))
    simp [hz]
  have hgrad : (∫ x in realScaledCube d 0 R, ∑ i, ‖complexDerivative f i x‖ ^ 2
      ∂standardLaw _) ≤ ∑ i, ‖(hg i).toLp (complexDerivative f i)‖ ^ 2 := by
    rw [integral_finsetSum]
    · apply Finset.sum_le_sum
      intro i _
      rw [norm_sq_toLp]
      exact setIntegral_le_integral ((hg i).integrable_norm_pow (by decide))
        (Eventually.of_forall (fun x => sq_nonneg _))
    · intro i _
      exact ((hg i).integrable_norm_pow (by decide)).integrableOn
  rw [hnorm]
  exact hbound.trans (add_le_add
    (mul_le_mul_of_nonneg_left hgrad
      (show 0 ≤ 4 * R ^ 2 / (n : ℝ) ^ 2 by positivity)) le_rfl)

end SFLean.Full.W.MGX122
