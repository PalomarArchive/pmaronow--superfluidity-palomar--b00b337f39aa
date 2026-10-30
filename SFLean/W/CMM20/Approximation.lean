module

public import SFLean.W.CMM20.Multipliers
public import SFLean.W.ACAL40.Convolution
public import SFLean.W.AMM18.Cell

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ContDiff Convolution

namespace SFLean.Full.W.CMM20

open SFLean.Full.Contrib SFLean.Full.Contrib.CMM SFLean.Full.Contrib.CMM20
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND
open SFLean.Full.Defs.Paths (R3 Start Length project euclideanLebesgue configurationLebesgue)

theorem project_canonical (L : Length) (x : R3) :
    project L (Thermal.Slab.canonical (.torus L) x) = project L x := by
  funext c
  exact (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0).left_inv (project L x c)

theorem project_sub_congr (L : Length) {x y : R3}
    (h : project L x = project L y) (z : R3) :
    project L (x - z) = project L (y - z) := by
  funext c
  change (((x c - z c : ℝ) : AddCircle L.val)) = (((y c - z c : ℝ) : AddCircle L.val))
  simp only [AddCircle.coe_sub]
  rw [show ((x c : ℝ) : AddCircle L.val) = ((y c : ℝ) : AddCircle L.val) from congrFun h c]

theorem colorLog_project (a : Application) (L : Length)
    (hgeo : a.q.geometry = .torus L) {x y : R3}
    (h : project L x = project L y) :
    colorLog a.geometry x = colorLog a.geometry y := by
  have hd : Thermal.Slab.distanceTo (.torus L) a.sites x =
      Thermal.Slab.distanceTo (.torus L) a.sites y := by
    simp only [Thermal.Slab.distanceTo, Thermal.Slab.distance, h]
  simp only [colorLog, colorWeight, PathJob.geometry, hgeo, Thermal.Slab.cutoff, hd]

theorem colorLog_bounded (a : Application) (ha : a.Valid) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |colorLog a.geometry x| ≤ M := by
  let B := a.geometry
  let M : ℝ := 1 + ∑ n, B.weight n
  have hw := (CMM20.path_colorBounds a ha).1
  have hM : 0 ≤ M := le_trans zero_le_one (le_add_of_nonneg_right
    (Finset.sum_nonneg fun n _ => hw n))
  refine ⟨M, hM, fun x => ?_⟩
  have hW : 1 ≤ colorWeight B x := le_add_of_nonneg_right
    (Finset.sum_nonneg fun n _ => mul_nonneg (hw n) (sq_nonneg _))
  have hWM : colorWeight B x ≤ M := by
    change 1 + ∑ n, B.weight n * B.cutoff n x ^ 2 ≤ 1 + ∑ n, B.weight n
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro n _
    have hc0 : 0 ≤ B.cutoff n x := F2SAN005.cutoff_nonneg _ _ _ _
    have hc1 : B.cutoff n x ≤ 1 := F2SAN005.cutoff_le_one _ _ _ _
    exact (mul_le_mul_of_nonneg_left (show B.cutoff n x ^ 2 ≤ 1 by nlinarith) (hw n)).trans_eq
      (mul_one _)
  have hl0 := Real.log_nonneg hW
  have hl1 := Real.log_le_self (lt_of_lt_of_le zero_lt_one hW).le
  change |(1 / 2 : ℝ) * Real.log (colorWeight B x)| ≤ M
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hl0)]
  linarith

def pointBump (n : ℕ) : ContDiffBump (0 : R3) where
  rIn := ((n : ℝ) + 1)⁻¹ / 2
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := half_pos (by positivity)
  rIn_lt_rOut := half_lt_self (by positivity)

theorem pointBump_tendsto :
    Tendsto (fun n => (pointBump n).rOut) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
    tendsto_natCast_atTop_atTop)

def smoothLog (a : Application) (n : ℕ) : R3 → ℝ :=
  ACAL40.mollified euclideanLebesgue (pointBump n) (colorLog a.geometry)

theorem smoothLog_smooth (a : Application) (ha : a.Valid) (n : ℕ) :
    ContDiff ℝ ∞ (smoothLog a n) := by
  let : euclideanLebesgue.IsAddHaarMeasure := by unfold euclideanLebesgue; infer_instance
  obtain ⟨L, hL⟩ := CMM20.colorLog_lipschitz a ha
  exact ACAL40.mollified_smooth _ _ hL.continuous

theorem smoothLog_lipschitz (a : Application) {L : ℝ≥0}
    (hL : LipschitzWith L (colorLog a.geometry)) (n : ℕ) :
    LipschitzWith L (smoothLog a n) := by
  let : euclideanLebesgue.IsAddHaarMeasure := by unfold euclideanLebesgue; infer_instance
  exact ACAL40.mollified_lipschitz _ _ hL

theorem smoothLog_bound (a : Application) (ha : a.Valid) {M : ℝ}
    (hM : ∀ x, |colorLog a.geometry x| ≤ M) (n : ℕ) (x : R3) :
    |smoothLog a n x| ≤ M := by
  let : euclideanLebesgue.IsAddHaarMeasure := by unfold euclideanLebesgue; infer_instance
  obtain ⟨L, hL⟩ := CMM20.colorLog_lipschitz a ha
  exact ACAL40.mollified_bound _ _ hL.continuous hM x

theorem smoothLog_project (a : Application) (L : Length)
    (hgeo : a.q.geometry = .torus L) (n : ℕ) {x y : R3}
    (h : project L x = project L y) :
    smoothLog a n x = smoothLog a n y := by
  apply integral_congr_ae
  exact .of_forall fun z => congrArg ((pointBump n).normed euclideanLebesgue z * ·)
    (colorLog_project a L hgeo (project_sub_congr _ h z))

theorem smoothLog_canonical (a : Application) (n : ℕ) (x : R3) :
    smoothLog a n ((pathCharts a).project x) = smoothLog a n x := by
  change smoothLog a n (Thermal.Slab.canonical a.q.geometry x) = _
  cases hgeo : a.q.geometry with
  | torus L => exact smoothLog_project a L hgeo n (project_canonical L x)
  | container U => rfl

theorem smoothLog_tendsto (a : Application) (ha : a.Valid) (x : R3) :
    Tendsto (fun n => smoothLog a n x) atTop (𝓝 (colorLog a.geometry x)) := by
  let : euclideanLebesgue.IsAddHaarMeasure := by unfold euclideanLebesgue; infer_instance
  obtain ⟨L, hL⟩ := CMM20.colorLog_lipschitz a ha
  exact ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := euclideanLebesgue) pointBump_tendsto hL.continuous x

theorem smoothLog_derivative_bound (a : Application) {L : ℝ≥0}
    (hL : LipschitzWith L (colorLog a.geometry)) (n : ℕ) (j : Fin 3) (x : R3) :
    |fderiv ℝ (smoothLog a n) x (EuclideanSpace.basisFun (Fin 3) ℝ j)| ≤ L := by
  calc
    _ ≤ ‖fderiv ℝ (smoothLog a n) x‖ *
        ‖EuclideanSpace.basisFun (Fin 3) ℝ j‖ := (fderiv ℝ _ x).le_opNorm _
    _ = ‖fderiv ℝ (smoothLog a n) x‖ := by rw [OrthonormalBasis.norm_eq_one, mul_one]
    _ ≤ L := norm_fderiv_le_of_lipschitz ℝ (smoothLog_lipschitz a hL n)

theorem smoothLog_derivative_tendsto (a : Application) (ha : a.Valid) :
    ∀ᵐ x ∂euclideanLebesgue, ∀ j : Fin 3,
      Tendsto (fun n => fderiv ℝ (smoothLog a n) x (EuclideanSpace.basisFun (Fin 3) ℝ j))
        atTop (𝓝 (coordinateDerivative a x j)) := by
  let : euclideanLebesgue.IsAddHaarMeasure := by unfold euclideanLebesgue; infer_instance
  obtain ⟨L, hL⟩ := CMM20.colorLog_lipschitz a ha
  have hl := ACAL40.mollified_fderiv_tendsto euclideanLebesgue hL
    (φ := pointBump) pointBump_tendsto (fun n => by dsimp [pointBump]; linarith)
  filter_upwards [hl] with x hx
  intro j
  have hh := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j)).continuous.tendsto _).comp hx
  change Tendsto (fun n => fderiv ℝ (smoothLog a n) x
    (EuclideanSpace.basisFun (Fin 3) ℝ j)) atTop
    (𝓝 (fderiv ℝ (colorLog a.geometry) x
      (EuclideanSpace.basisFun (Fin 3) ℝ j))) at hh
  simpa only [coordinateDerivative, CMM20.colorLog_eq] using hh

theorem smoothLog_derivative_tendsto_sector (a : Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    ∀ᵐ X ∂a.geometry.law.restrict (colorAllowed a.geometry σ),
      ∀ p : Fin a.q.N × Fin 3,
        Tendsto (fun n => fderiv ℝ (smoothLog a n) (X p.1)
          (EuclideanSpace.basisFun (Fin 3) ℝ p.2))
          atTop (𝓝 (coordinateDerivative a (X p.1) p.2)) := by
  let : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  have h := ae_all_iff.mpr fun i : Fin a.q.N =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin a.q.N => euclideanLebesgue) (i := i)).eventually
      (smoothLog_derivative_tendsto a ha)
  have hconfig : ∀ᵐ X ∂configurationLebesgue a.q.N,
      ∀ p : Fin a.q.N × Fin 3,
        Tendsto (fun n => fderiv ℝ (smoothLog a n) (X p.1)
          (EuclideanSpace.basisFun (Fin 3) ℝ p.2))
          atTop (𝓝 (coordinateDerivative a (X p.1) p.2)) := by
    filter_upwards [h] with X hX
    exact fun p => hX p.1 p.2
  apply ae_restrict_of_ae
  change ∀ᵐ X ∂Thermal.Slab.positionLaw a.q.geometry a.q.N, _
  cases a.q.geometry with
  | torus L => exact ae_restrict_of_ae hconfig
  | container U => exact hconfig

end SFLean.Full.W.CMM20
