module

public import SFLean.W.THW046.TorusCore

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW046

abbrev cartesianLaw : Measure OAI.HardSphere.SphericalCoordinates.Point :=
  MeasureTheory.MeasureSpace.volume

def cartesianConfigLaw (n : ℕ) : Measure (Fin n → OAI.HardSphere.SphericalCoordinates.Point) :=
  Measure.pi (fun _ => cartesianLaw)

def cartesianBox (n : ℕ) (b : OAI.HardSphere.SphericalCoordinates.Point) (l : ℝ) :
    Set (Fin n → OAI.HardSphere.SphericalCoordinates.Point) :=
  Set.univ.pi (fun _ => OAI.HardSphere.SphericalCoordinates.cube b l)

theorem measurableSet_cartesianBox (n : ℕ) (b : OAI.HardSphere.SphericalCoordinates.Point)
    (l : ℝ) : MeasurableSet (cartesianBox n b l) := by
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem cartesianBoxLaw (n : ℕ) (b : OAI.HardSphere.SphericalCoordinates.Point) (l : ℝ) :
    Measure.pi (fun _ : Fin n => cartesianLaw.restrict
      (OAI.HardSphere.SphericalCoordinates.cube b l)) =
    (cartesianConfigLaw n).restrict (cartesianBox n b l) := by
  exact (Measure.restrict_pi_pi _ _).symm

theorem lintegral_cartesianBox {n : ℕ} (b : OAI.HardSphere.SphericalCoordinates.Point)
    (l : ℝ) (H : (Fin n → OAI.HardSphere.SphericalCoordinates.Point) → ℝ≥0∞)
    (hz : ∀ X ∉ cartesianBox n b l, H X = 0) :
    (∫⁻ X, H X ∂cartesianConfigLaw n) =
      ∫⁻ X, H X ∂Measure.pi (fun _ : Fin n => cartesianLaw.restrict
        (OAI.HardSphere.SphericalCoordinates.cube b l)) := by
  rw [cartesianBoxLaw, ← lintegral_indicator (measurableSet_cartesianBox n b l)]
  apply lintegral_congr
  intro X
  by_cases hX : X ∈ cartesianBox n b l
  · exact (Set.indicator_of_mem hX H).symm
  · rw [Set.indicator_of_notMem hX H, hz X hX]

theorem full_active_grid {n m : ℕ} [NeZero m] {L : OAI.HardSphere.Length} {r l : ℝ}
    (hl : 0 < l) (hL : L.val = (m : ℝ)*l)
    (b : OAI.HardSphere.SphericalCoordinates.Point) (p : Fin n → Prop) [DecidablePred p]
    {F : (Fin n → OAI.HardSphere.SphericalCoordinates.Point) → ℂ}
    (hF : ContDiff ℝ 1 F) (hr : 0 < r)
    (hz : ∀ X i k, i ≠ k →
      OAI.HardSphere.SphericalCoordinates.sqRadius (X i-X k) ≤ r^2 → F X = 0)
    (hs : Function.support F ⊆ cartesianBox n b L.val) :
    (∫⁻ X, (OAI.HardSphere.gridActiveCount hl hL b p
        (OAI.HardSphere.cubeParameter n L X) : ℝ≥0∞) * ENNReal.ofReal (‖F X‖^2)
        ∂cartesianConfigLaw n) ≤
      ENNReal.ofReal (Real.sqrt 3*l^3/r) *
        ∑ i : {i // p i}, ∫⁻ X,
          ENNReal.ofReal (OAI.HardSphere.SphericalCoordinates.particleGradSq F i.val X)
          ∂cartesianConfigLaw n := by
  rw [lintegral_cartesianBox b L.val _ (by
    intro X hX
    have h : F X = 0 := by
      by_contra h
      exact hX (hs h)
    simp only [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero, mul_zero])]
  have hm : Measure.pi (fun _ : Fin n => cartesianLaw.restrict
      (OAI.HardSphere.SphericalCoordinates.cube b L.val)) =
      ∑ σ : Fin n → OAI.HardSphere.CubeCell m,
        OAI.HardSphere.gridSectorMeasure n m b l σ := by
    change Measure.pi (fun _ : Fin n => (MeasureTheory.MeasureSpace.volume :
      Measure OAI.HardSphere.SphericalCoordinates.Point).restrict
        (OAI.HardSphere.SphericalCoordinates.cube b L.val)) = _
    rw [hL, OAI.HardSphere.SphericalCoordinates.cube_configuration_subdivision b hl.le,
      Measure.sum_fintype]
    rfl
  rw [hm, lintegral_finsetSum_measure]
  have he : (∑ σ : Fin n → OAI.HardSphere.CubeCell m,
      ∫⁻ X, (OAI.HardSphere.gridActiveCount hl hL b p
        (OAI.HardSphere.cubeParameter n L X) : ℝ≥0∞) * ENNReal.ofReal (‖F X‖^2)
        ∂OAI.HardSphere.gridSectorMeasure n m b l σ) =
      ∑ σ : Fin n → OAI.HardSphere.CubeCell m,
        ((OAI.HardSphere.SphericalCoordinates.activeLabels
          (fun i : {i // p i} => σ i.val)).card : ℝ≥0∞) *
        (∫⁻ X, ENNReal.ofReal (‖F X‖^2)
          ∂OAI.HardSphere.gridSectorMeasure n m b l σ) := by
    apply Finset.sum_congr rfl
    intro σ _
    rw [← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_congr_ae
    filter_upwards [OAI.HardSphere.gridSector_site_ae hl hL b σ] with X hX
    have hf : (fun i : {i // p i} => OAI.HardSphere.gridSite hl hL b
        (OAI.HardSphere.cubeParameter n L X i.val)) = (fun i : {i // p i} => σ i.val) :=
      funext (fun i => hX i.val)
    simp only [OAI.HardSphere.gridActiveCount, hf]
  rw [he]
  apply (OAI.HardSphere.SphericalCoordinates.selected_subdivided_active_capacity
    (j := m) hF p hr hl.le b hz).trans
  gcongr
  change (Measure.pi (fun _ : Fin n => cartesianLaw.restrict
    (OAI.HardSphere.SphericalCoordinates.cube b ((m : ℝ)*l)))) ≤ cartesianConfigLaw n
  rw [← hL, cartesianBoxLaw]
  exact Measure.restrict_le_self

theorem full_near_grid {n m : ℕ} [NeZero m] {L : OAI.HardSphere.Length} {r l s : ℝ}
    (hl : 0 < l) (hL : L.val = (m : ℝ)*l) (hs : 4*s < l)
    (p : Fin n → Prop) [DecidablePred p]
    {F : (Fin n → OAI.HardSphere.SphericalCoordinates.Point) → ℂ}
    (hF : ContDiff ℝ 1 F) (hr : 0 < r)
    (hz : ∀ X i k, i ≠ k →
      OAI.HardSphere.SphericalCoordinates.sqRadius (X i-X k) ≤ r^2 → F X = 0)
    (hsupp : ∀ b : Fin 3 → Bool,
      Function.support F ⊆ cartesianBox n (OAI.HardSphere.halfGridBase l b) L.val) :
    (∫⁻ X, ((OAI.HardSphere.nearLabels p s (OAI.HardSphere.cubeParameter n L X)).card : ℝ≥0∞) *
        ENNReal.ofReal (‖F X‖^2) ∂cartesianConfigLaw n) ≤
      ENNReal.ofReal (8*Real.sqrt 3*l^3/r) *
        ∑ i : {i // p i}, ∫⁻ X,
          ENNReal.ofReal (OAI.HardSphere.SphericalCoordinates.particleGradSq F i.val X)
          ∂cartesianConfigLaw n := by
  calc
    _ ≤ ∫⁻ X, (∑ b : Fin 3 → Bool,
        (OAI.HardSphere.gridActiveCount hl hL (OAI.HardSphere.halfGridBase l b) p
          (OAI.HardSphere.cubeParameter n L X) : ℝ≥0∞)) *
        ENNReal.ofReal (‖F X‖^2) ∂cartesianConfigLaw n := by
      apply lintegral_mono
      intro X
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact_mod_cast OAI.HardSphere.nearLabels_card_le_grids hl hL hs p
        (OAI.HardSphere.cubeParameter n L X)
    _ = ∑ b : Fin 3 → Bool, ∫⁻ X,
        (OAI.HardSphere.gridActiveCount hl hL (OAI.HardSphere.halfGridBase l b) p
          (OAI.HardSphere.cubeParameter n L X) : ℝ≥0∞) *
        ENNReal.ofReal (‖F X‖^2) ∂cartesianConfigLaw n := by
      simp_rw [Finset.sum_mul]
      apply lintegral_finsetSum
      intro b _
      exact (((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
        (OAI.HardSphere.measurable_gridActiveCount hl hL (OAI.HardSphere.halfGridBase l b) p)).comp
          (OAI.HardSphere.cubeParameter_preserving n L).measurable).mul
            (hF.continuous.measurable.norm.pow_const 2).ennreal_ofReal
    _ ≤ ∑ _b : Fin 3 → Bool, ENNReal.ofReal (Real.sqrt 3*l^3/r) *
        ∑ i : {i // p i}, ∫⁻ X,
          ENNReal.ofReal (OAI.HardSphere.SphericalCoordinates.particleGradSq F i.val X)
          ∂cartesianConfigLaw n :=
      Finset.sum_le_sum (fun b _ => full_active_grid hl hL _ p hF hr hz (hsupp b))
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      norm_num only [show 2^3 = 8 by norm_num]
      rw [show (8 : ℝ≥0∞) = ENNReal.ofReal (8 : ℝ) by norm_num, ← mul_assoc,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
      congr 2
      ring

end SFLean.Full.W.THW046
