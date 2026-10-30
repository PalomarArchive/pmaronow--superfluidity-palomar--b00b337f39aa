module

public import SFLean.W.THW046.EuclideanGrid

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW046

open SFLean.Full.Thermal.Energy

theorem configurationFin_preserving_full (n : ℕ) (U : Set Point) :
    MeasurePreserving (OAI.HardSphere.SphericalCoordinates.configurationFin n)
      (cartesianConfigLaw n) (configLaw (.container U) n) := by
  have hp : MeasurePreserving OAI.HardSphere.SphericalCoordinates.pointFin cartesianLaw
      euclideanLaw := by
    let μ : Measure ℝ := MeasureTheory.MeasureSpace.volume
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0).symm
    have h2 := (MeasurePreserving.id μ).prod (measurePreserving_piFinTwo (fun _ : Fin 2 => μ)).symm
    simp only [euclideanLaw, realLaw_eq]
    convert h1.comp h2 using 1
    funext x i
    fin_cases i <;> rfl
  simp only [euclideanLaw, realLaw_eq] at hp
  change MeasurePreserving _ (cartesianConfigLaw n)
    (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin 3 => realLaw)))
  rw [realLaw_eq]
  exact measurePreserving_pi _ _ (fun _ : Fin n => hp)

def shiftedFin (n : ℕ) (C : ℝ) (X : Fin n → OAI.HardSphere.SphericalCoordinates.Point) :
    Config n := OAI.HardSphere.SphericalCoordinates.configurationFin n X - fun _ _ => C

theorem shiftedFin_preserving (n : ℕ) (U : Set Point) (C : ℝ) :
    MeasurePreserving (shiftedFin n C) (cartesianConfigLaw n) (configLaw (.container U) n) := by
  have ht : MeasurePreserving (fun Y : Config n => Y - fun _ _ => C)
      (configLaw (.container U) n) (configLaw (.container U) n) := by
    change MeasurePreserving _ (Measure.pi (fun _ : Fin n =>
      Measure.pi (fun _ : Fin 3 => realLaw))) _
    simp only [realLaw_eq]
    exact measurePreserving_sub_right _ _
  exact ht.comp (configurationFin_preserving_full n U)

theorem shiftedFin_smooth (n : ℕ) (C : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (shiftedFin n C) :=
  (OAI.HardSphere.SphericalCoordinates.configurationFin n).contDiff.sub contDiff_const

theorem shiftedFin_distance {n : ℕ} (U : Set Point) (C : ℝ)
    (X : Fin n → OAI.HardSphere.SphericalCoordinates.Point) (i k : Fin n) :
    distance (.container U) (shiftedFin n C X i) (shiftedFin n C X k) =
      Real.sqrt (OAI.HardSphere.SphericalCoordinates.sqRadius (X i-X k)) := by
  change Real.sqrt (∑ c, (shiftedFin n C X i c-shiftedFin n C X k c)^2) = _
  congr 1
  rw [OAI.HardSphere.SphericalCoordinates.sqRadius_eq_sum]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  change (OAI.HardSphere.SphericalCoordinates.pointFin (X i) c-C) -
      (OAI.HardSphere.SphericalCoordinates.pointFin (X k) c-C) =
        OAI.HardSphere.SphericalCoordinates.pointFin (X i-X k) c
  rw [map_sub]
  simp only [Pi.sub_apply]
  ring

theorem shiftedFin_nearCount_le {n : ℕ} (U : Set Point) (C : ℝ)
    (L : OAI.HardSphere.Length) (I : Finset (Fin n)) {s : ℝ} (hs : 0 ≤ s)
    (X : Fin n → OAI.HardSphere.SphericalCoordinates.Point) :
    nearCount (.container U) I s (shiftedFin n C X) ≤
      (OAI.HardSphere.nearLabels (fun i => i ∈ I) s (OAI.HardSphere.cubeParameter n L X)).card := by
  change nearCount (.container U) I s (shiftedFin n C X) ≤
    (OAI.HardSphere.nearLabels (fun i => i ∈ I) s
      (OAI.HardSphere.project n L (OAI.HardSphere.SphericalCoordinates.configurationFin n X))).card
  rw [← nearCount_project (L := L) I s (OAI.HardSphere.SphericalCoordinates.configurationFin n X)]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, k, hk, hki, hd⟩ := Finset.mem_filter.mp hi
  rw [shiftedFin_distance] at hd
  have hd' := OAI.HardSphere.cubeParameter_distance L X i k (by positivity)
    ((Real.sqrt_le_iff.mp hd).2)
  exact Finset.mem_filter.mpr ⟨hi, k, hk, hki, hd'⟩

theorem shiftedFin_collision_zero {n : ℕ} (U : Set Point) (C : ℝ) {r : ℝ}
    (hr : 0 < r) {f : Config n → ℂ}
    (hz : tsupport f ⊆ allowed (.container U) r n univ)
    (X : Fin n → OAI.HardSphere.SphericalCoordinates.Point) (i k : Fin n) (hik : i ≠ k)
    (hd : OAI.HardSphere.SphericalCoordinates.sqRadius (X i-X k) ≤ r^2) :
    f (shiftedFin n C X) = 0 := by
  by_contra hf
  have h := (hz (subset_tsupport _ hf)).2 i k hik
  rw [shiftedFin_distance] at h
  exact (not_lt_of_ge (Real.sqrt_le_iff.mpr ⟨hr.le, hd⟩)) h

theorem shiftedFin_derivative {n : ℕ} (C : ℝ) {f : Config n → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (X : Fin n → OAI.HardSphere.SphericalCoordinates.Point) (i : Fin n) (c : Fin 3) :
    fderiv ℝ (fun X => f (shiftedFin n C X)) X
      (Pi.single i (![OAI.HardSphere.SphericalCoordinates.axis0,
        OAI.HardSphere.SphericalCoordinates.axis1, OAI.HardSphere.SphericalCoordinates.axis2] c)) =
      derivative n f (i,c) (shiftedFin n C X) := by
  have h := ((hf.differentiable (by simp) (shiftedFin n C X)).hasFDerivAt).comp X
    ((OAI.HardSphere.SphericalCoordinates.configurationFin n).hasFDerivAt.sub_const (fun _ _ => C))
  change fderiv ℝ (f ∘ shiftedFin n C) X _ = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply,
    OAI.HardSphere.SphericalCoordinates.configurationFin_single]
  rfl

theorem shiftedFin_gradient {n : ℕ} (C : ℝ) {f : Config n → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (X : Fin n → OAI.HardSphere.SphericalCoordinates.Point) (i : Fin n) :
    OAI.HardSphere.SphericalCoordinates.particleGradSq (fun X => f (shiftedFin n C X)) i X =
      ∑ c : Fin 3, ‖derivative n f (i,c) (shiftedFin n C X)‖^2 := by
  have h0 := shiftedFin_derivative C hf X i 0
  have h1 := shiftedFin_derivative C hf X i 1
  have h2 := shiftedFin_derivative C hf X i 2
  change fderiv ℝ (fun X => f (shiftedFin n C X)) X
    (Pi.single i OAI.HardSphere.SphericalCoordinates.axis0) = _ at h0
  change fderiv ℝ (fun X => f (shiftedFin n C X)) X
    (Pi.single i OAI.HardSphere.SphericalCoordinates.axis1) = _ at h1
  change fderiv ℝ (fun X => f (shiftedFin n C X)) X
    (Pi.single i OAI.HardSphere.SphericalCoordinates.axis2) = _ at h2
  simp only [OAI.HardSphere.SphericalCoordinates.particleGradSq, h0, h1, h2,
    Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.sum_univ_zero, add_zero]
  ring

theorem shiftedFin_gradient_lintegral {n : ℕ} (U : Set Point) (C : ℝ) {f : Config n → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hd : ∀ p, MemLp (derivative n f p) 2 (configLaw (.container U) n)) (i : Fin n) :
    (∫⁻ X, ENNReal.ofReal (OAI.HardSphere.SphericalCoordinates.particleGradSq
        (fun X => f (shiftedFin n C X)) i X) ∂cartesianConfigLaw n) =
      ∑ c : Fin 3, ENNReal.ofReal (‖(hd (i,c)).toLp (derivative n f (i,c))‖^2) := by
  simp_rw [shiftedFin_gradient C hf,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  have hm (c : Fin 3) : Measurable (fun Y : Config n =>
      ENNReal.ofReal (‖derivative n f (i,c) Y‖^2)) :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.norm.pow_const 2).ennreal_ofReal
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro c _
    rw [(shiftedFin_preserving n U C).lintegral_comp (hm c)]
    exact (OAI.HardSphere.smooth_norm_lintegral (hd (i,c))).symm
  · intro c _
    exact (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
      (shiftedFin_preserving n U C).measurable).norm.pow_const 2 |>.ennreal_ofReal

end SFLean.Full.W.THW046
