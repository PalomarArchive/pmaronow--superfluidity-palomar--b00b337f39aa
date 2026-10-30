module

public import SFLean.W.UFK13O.CompUnitSplit
public import SFLean.W.HFKA04.Kernel

@[expose] public section

/-! The free bridge disintegration for arbitrary positive diagonal rates, transported from
the unit-rate case by the diagonal coordinate scaling. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK13O.Comp
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK12S SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.HFKA (diagonalScale)
open SFLean.Full.W.HFKA04 (scaleJacobian scaleJacobian_pos scaleEquiv scale_map_law gaussian_scale)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem continuous_diagonalScale (κ : ι → ℝ) : Continuous (diagonalScale κ) := by
  unfold diagonalScale
  fun_prop

/-- Pointwise diagonal scaling of a path. -/
def pathScale (κ : ι → ℝ) : C(Time, Euclidean ι) → C(Time, Euclidean ι) :=
  ContinuousMap.comp ⟨diagonalScale κ, continuous_diagonalScale κ⟩

omit [DecidableEq ι] in
theorem continuous_pathScale (κ : ι → ℝ) : Continuous (pathScale κ) :=
  ContinuousMap.continuous_postcomp _

theorem bridgePath_scale (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Duration)
    (x y : Euclidean ι) :
    HFKA.euclideanBridgePath ι κ t (diagonalScale κ x) (diagonalScale κ y) =
      pathScale κ ∘ HFKA.euclideanBridgePath ι (fun _ => 1) t x y := by
  funext ω
  ext1 s
  exact HFKA.diagonalScale_bridge ι κ hκ t x y ω s

theorem bridgeMeasure_scale (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Duration)
    (x y : Euclidean ι) :
    euclideanBridgeMeasure ι κ t (diagonalScale κ x) (diagonalScale κ y) =
      ENNReal.ofReal (scaleJacobian κ)⁻¹ •
        (euclideanBridgeMeasure ι (fun _ => 1) t x y).map (pathScale κ) := by
  have hJ := scaleJacobian_pos hκ
  have hp := HFKA.measurable_euclideanBridgePath ι (fun _ => 1) t x y
  unfold euclideanBridgeMeasure
  rw [gaussian_scale κ hκ, ENNReal.ofReal_mul (inv_nonneg.2 hJ.le),
    Measure.map_smul _ (continuous_pathScale κ).measurable.aemeasurable, smul_smul,
    Measure.map_map (continuous_pathScale κ).measurable hp, bridgePath_scale κ hκ]

theorem law_scale (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    euclideanLaw ι =
      ENNReal.ofReal (scaleJacobian κ) • (euclideanLaw ι).map (diagonalScale κ) := by
  have hJ := scaleJacobian_pos hκ
  rw [scale_map_law κ hκ, smul_smul, ← ENNReal.ofReal_mul hJ.le,
    mul_inv_cancel₀ hJ.ne', ENNReal.ofReal_one, one_smul]

theorem EuclideanBridgeDisintegrationStatement_holds :
    EuclideanBridgeDisintegrationStatement := by
  intro ι _ _ κ hκ s t x z
  obtain ⟨x, rfl⟩ : ∃ x', diagonalScale κ x' = x :=
    ⟨(scaleEquiv κ hκ).symm x, (scaleEquiv κ hκ).apply_symm_apply x⟩
  obtain ⟨z, rfl⟩ : ∃ z', diagonalScale κ z' = z :=
    ⟨(scaleEquiv κ hκ).symm z, (scaleEquiv κ hκ).apply_symm_apply z⟩
  have hJ := scaleJacobian_pos hκ
  set c : ℝ≥0∞ := ENNReal.ofReal (scaleJacobian κ)⁻¹ with hc
  have hS := (continuous_pathScale κ).measurable
  have hSS : Measurable (Prod.map (pathScale κ) (pathScale κ)) := hS.prodMap hS
  have hsplit := (UFK12S.continuous_splitPath (X := Euclidean ι) s t).measurable
  have hcomm : splitPath s t ∘ pathScale κ =
      Prod.map (pathScale κ) (pathScale κ) ∘ splitPath s t := rfl
  let K1 : Euclidean ι → Measure (C(Time, Euclidean ι) × C(Time, Euclidean ι)) :=
    fun y => (euclideanBridgeMeasure ι (fun _ => 1) s x y).prod
      (euclideanBridgeMeasure ι (fun _ => 1) t y z)
  let Kk : Euclidean ι → Measure (C(Time, Euclidean ι) × C(Time, Euclidean ι)) :=
    fun y => (euclideanBridgeMeasure ι κ s (diagonalScale κ x) y).prod
      (euclideanBridgeMeasure ι κ t y (diagonalScale κ z))
  have hK1 : Measurable K1 := PATH012.measurable_family_prod
    (UFK12S.measurable_euclideanBridgeMeasure (fun _ => 1) s).of_uncurry_left
    (UFK12S.measurable_euclideanBridgeMeasure (fun _ => 1) t).of_uncurry_right
    (fun y => UFK12S.euclideanBridgeMeasure_finite (fun _ => 1) s x y)
    (fun y => UFK12S.euclideanBridgeMeasure_finite (fun _ => 1) t y z)
  have hKk : Measurable Kk := PATH012.measurable_family_prod
    (UFK12S.measurable_euclideanBridgeMeasure κ s).of_uncurry_left
    (UFK12S.measurable_euclideanBridgeMeasure κ t).of_uncurry_right
    (fun y => UFK12S.euclideanBridgeMeasure_finite κ s _ y)
    (fun y => UFK12S.euclideanBridgeMeasure_finite κ t y _)
  have hKs (y : Euclidean ι) : Kk (diagonalScale κ y) =
      (c * c) • (K1 y).map (Prod.map (pathScale κ) (pathScale κ)) := by
    let : IsFiniteMeasure (euclideanBridgeMeasure ι (fun _ => 1) s x y) :=
      UFK12S.euclideanBridgeMeasure_finite (fun _ => 1) s x y
    let : IsFiniteMeasure (euclideanBridgeMeasure ι (fun _ => 1) t y z) :=
      UFK12S.euclideanBridgeMeasure_finite (fun _ => 1) t y z
    let : IsFiniteMeasure ((euclideanBridgeMeasure ι (fun _ => 1) t y z).map (pathScale κ)) :=
      Measure.isFiniteMeasure_map _ _
    simp only [Kk, K1]
    rw [bridgeMeasure_scale κ hκ, bridgeMeasure_scale κ hκ, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, Measure.map_prod_map _ _ hS hS]
  have hlhs : (euclideanBridgeMeasure ι κ (addDuration s t) (diagonalScale κ x)
      (diagonalScale κ z)).map (splitPath s t) =
      c • (euclideanLaw ι).bind (fun y => (K1 y).map (Prod.map (pathScale κ) (pathScale κ))) := by
    rw [bridgeMeasure_scale κ hκ, Measure.map_smul _ hsplit.aemeasurable,
      Measure.map_map hsplit hS, hcomm, ← Measure.map_map hSS hsplit, unit_disintegration,
      map_bind _ hK1 hSS]
  have hrhs : (euclideanLaw ι).bind Kk =
      c • (euclideanLaw ι).bind (fun y => (K1 y).map (Prod.map (pathScale κ) (pathScale κ))) := by
    have hm : Measurable (fun y => (K1 y).map (Prod.map (pathScale κ) (pathScale κ))) :=
      (Measure.measurable_map _ hSS).comp hK1
    conv_lhs => rw [law_scale κ hκ]
    rw [Measure.bind_smul _ _ hKk.aemeasurable,
      PATH018.bind_map_left _ (continuous_diagonalScale κ).measurable hKk]
    rw [show Kk ∘ diagonalScale κ = fun y =>
      (c * c) • (K1 y).map (Prod.map (pathScale κ) (pathScale κ)) from funext hKs,
      bind_const_smul _ hm, smul_smul]
    congr 1
    rw [hc, ← mul_assoc, ← ENNReal.ofReal_mul hJ.le, mul_inv_cancel₀ hJ.ne',
      ENNReal.ofReal_one, one_mul]
  rw [hlhs]
  exact hrhs.symm

end SFLean.Full.W.UFK13O.Comp
