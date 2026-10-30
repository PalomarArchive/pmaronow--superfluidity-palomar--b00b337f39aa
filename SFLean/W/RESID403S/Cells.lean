module

public import SFLean.W.MGX122.CellBounds

@[expose] public section

noncomputable section
open MeasureTheory Set Function
open scoped ContDiff BigOperators

namespace SFLean.Full.W.RESID403S
open SFLean.Full.W.OPW020 SFLean.Full.W.MGX122

def cubeMeasure (d : ℕ) (R : ℝ) : Measure (Fin d → ℝ) :=
  (standardLaw _).restrict (realScaledCube d 0 R)

theorem scaledCell_subset_cube {d : ℕ} {R : ℝ} {n : ℕ}
    (hn : 0 < n) (k : Fin d → Fin n) :
    scaledCell R n k ⊆ realScaledCube d 0 R := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, realCubeCell_subset hn k hx, by simp⟩

def restrictedAverage {d : ℕ} (R : ℝ) (n : ℕ) (k : Fin d → Fin n) :
    Lp ℂ 2 (cubeMeasure d R) →L[ℂ] ℂ :=
  (R ^ d * (2 / (n : ℝ)) ^ d)⁻¹ •
    innerSL ℂ (indicatorConstLp (μ := cubeMeasure d R) 2
      (scaledCell_compact R n k).measurableSet
      (ne_top_of_le_ne_top (scaledCell_compact R n k).measure_ne_top
        (Measure.restrict_apply_le _ _)) (1 : ℂ))

theorem restrictedAverage_toLp {d : ℕ} (R : ℝ) {n : ℕ} (hn : 0 < n)
    (k : Fin d → Fin n) {f : (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (cubeMeasure d R)) :
    restrictedAverage R n k (hf.toLp f) =
      ((R ^ d * (2 / (n : ℝ)) ^ d)⁻¹ : ℝ) •
        ∫ x in scaledCell R n k, f x ∂standardLaw _ := by
  change ((R ^ d * (2 / (n : ℝ)) ^ d)⁻¹ : ℝ) • inner ℂ _ (hf.toLp f) = _
  rw [L2.inner_indicatorConstLp_one]
  congr 1
  have hsub := scaledCell_subset_cube (R := R) hn k
  have heq : (cubeMeasure d R).restrict (scaledCell R n k) =
      (standardLaw _).restrict (scaledCell R n k) := by
    rw [cubeMeasure, Measure.restrict_restrict (scaledCell_compact R n k).measurableSet,
      inter_eq_left.mpr hsub]
  rw [← heq]
  exact integral_congr_ae (ae_restrict_of_ae hf.coeFn_toLp)

theorem complex_restricted_cell_bound {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : 0 < n) (f : (Fin d → ℝ) → ℂ) (hfd : ContDiff ℝ ∞ f)
    (hf : MemLp f 2 (cubeMeasure d R))
    (hg : ∀ i, MemLp (complexDerivative f i) 2 (cubeMeasure d R)) :
    ‖hf.toLp f‖ ^ 2 ≤ (4 * R ^ 2 / (n : ℝ) ^ 2) *
      (∑ i, ‖(hg i).toLp (complexDerivative f i)‖ ^ 2) +
      R ^ d * ∑ k : Fin d → Fin n, (2 / (n : ℝ)) ^ d *
        ‖restrictedAverage R n k (hf.toLp f)‖ ^ 2 := by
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
        complexPart b (restrictedAverage R n k (hf.toLp f)) := by
    rw [restrictedAverage_toLp R hn, map_smul]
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
  have henergy : (∫ x in realScaledCube d 0 R, ∑ i, ‖complexDerivative f i x‖ ^ 2
      ∂standardLaw _) =
      (∫ x in realScaledCube d 0 R, ∑ i, (coordPartial (W true) x i) ^ 2 ∂standardLaw _) +
      (∫ x in realScaledCube d 0 R, ∑ i, (coordPartial (W false) x i) ^ 2 ∂standardLaw _) := by
    simp only [W, complexPart_derivative _ hfd]
    simp_rw [complex_norm_sq_parts, Finset.sum_add_distrib]
    simp only [W, complexPart_derivative _ hfd] at hE
    exact integral_add (hi _ (hE true)) (hi _ (hE false))
  have hcell : (∑ k : Fin d → Fin n, (2 / (n : ℝ)) ^ d *
      ‖restrictedAverage R n k (hf.toLp f)‖ ^ 2) =
      (∑ k : Fin d → Fin n, (2 / (n : ℝ)) ^ d *
        (complexPart true (restrictedAverage R n k (hf.toLp f))) ^ 2) +
      (∑ k : Fin d → Fin n, (2 / (n : ℝ)) ^ d *
        (complexPart false (restrictedAverage R n k (hf.toLp f))) ^ 2) := by
    simp_rw [complex_norm_sq_parts, mul_add, Finset.sum_add_distrib]
  have hbound : (∫ x in realScaledCube d 0 R, ‖f x‖ ^ 2 ∂standardLaw _) ≤
      (4 * R ^ 2 / (n : ℝ) ^ 2) *
        (∫ x in realScaledCube d 0 R, ∑ i, ‖complexDerivative f i x‖ ^ 2 ∂standardLaw _) +
      R ^ d * ∑ k : Fin d → Fin n, (2 / (n : ℝ)) ^ d *
        ‖restrictedAverage R n k (hf.toLp f)‖ ^ 2 := by
    rw [hleft, henergy, hcell]
    linarith [hb true, hb false]
  have hnorm : ‖hf.toLp f‖ ^ 2 =
      ∫ x in realScaledCube d 0 R, ‖f x‖ ^ 2 ∂standardLaw _ := norm_sq_toLp hf
  have hgrad : (∫ x in realScaledCube d 0 R, ∑ i, ‖complexDerivative f i x‖ ^ 2
      ∂standardLaw _) = ∑ i, ‖(hg i).toLp (complexDerivative f i)‖ ^ 2 := by
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => (norm_sq_toLp (hg i)).symm)
    · intro i _
      exact (hg i).integrable_norm_pow (by decide)
  rwa [← hnorm, hgrad] at hbound

def gridIndex (d n : ℕ) : Fin (n ^ d) ≃ (Fin d → Fin n) :=
  (finCongr (by simp)).trans (Fintype.equivFin _).symm

def cellCoordinates {d : ℕ} (R : ℝ) (n : ℕ) :
    Lp ℂ 2 (cubeMeasure d R) →L[ℂ] (Fin (n ^ d) → ℂ) :=
  ContinuousLinearMap.pi (fun i =>
    (Real.sqrt (R ^ d * (2 / (n : ℝ)) ^ d) : ℂ) •
      restrictedAverage R n (gridIndex d n i))

theorem cellCoordinates_sum {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (n : ℕ)
    (u : Lp ℂ 2 (cubeMeasure d R)) :
    (∑ j, ‖cellCoordinates R n u j‖ ^ 2) =
      R ^ d * ∑ k : Fin d → Fin n, (2 / (n : ℝ)) ^ d *
        ‖restrictedAverage R n k u‖ ^ 2 := by
  let w : ℝ := R ^ d * (2 / (n : ℝ)) ^ d
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hF (j : Fin (n ^ d)) :
      ‖cellCoordinates R n u j‖ ^ 2 =
        w * ‖restrictedAverage R n (gridIndex d n j) u‖ ^ 2 := by
    change ‖(Real.sqrt w : ℂ) * restrictedAverage R n (gridIndex d n j) u‖ ^ 2 =
      w * ‖restrictedAverage R n (gridIndex d n j) u‖ ^ 2
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg w), mul_pow, Real.sq_sqrt hw]
  simp_rw [hF]
  rw [(gridIndex d n).sum_comp (fun k => w * ‖restrictedAverage R n k u‖ ^ 2)]
  dsimp [w]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem cellCoordinates_bound {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : 0 < n) (f : (Fin d → ℝ) → ℂ) (hfd : ContDiff ℝ ∞ f)
    (hf : MemLp f 2 (cubeMeasure d R))
    (hg : ∀ i, MemLp (complexDerivative f i) 2 (cubeMeasure d R)) :
    ‖hf.toLp f‖ ^ 2 ≤ (4 * R ^ 2 / (n : ℝ) ^ 2) *
      (∑ i, ‖(hg i).toLp (complexDerivative f i)‖ ^ 2) +
      ∑ j, ‖cellCoordinates R n (hf.toLp f) j‖ ^ 2 := by
  rw [cellCoordinates_sum hR.le]
  exact complex_restricted_cell_bound hR hn f hfd hf hg

end SFLean.Full.W.RESID403S
