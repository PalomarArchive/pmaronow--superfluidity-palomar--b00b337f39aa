module

public import SFLean.W.THW045.Counts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW045

open SFLean.Full.Thermal.Energy

abbrev DonorPoint := OAI.HardSphere.SphericalCoordinates.Point

def pointTuple (x : Point) : DonorPoint := (x 0, x 1, x 2)

theorem pointFin_pointTuple (x : Point) :
    OAI.HardSphere.SphericalCoordinates.pointFin (pointTuple x) = x := by
  ext c
  fin_cases c <;> rfl

theorem realLaw_eq_lebesgue : realLaw = (volume : Measure ℝ) :=
  OrthonormalBasis.addHaar_eq_volume (stdOrthonormalBasis ℝ ℝ)

theorem cube_restrict_eq_pi (c : Point) (l : ℝ) :
    euclideanLaw.restrict (cube c l) =
      Measure.pi (fun a => realLaw.restrict (Icc (c a) (c a + l))) := by
  have hc : cube c l = univ.pi (fun a => Icc (c a) (c a + l)) := by
    ext x
    simp [cube, Pi.le_def, forall_and]
  rw [hc, euclideanLaw, realLaw_eq_lebesgue, Measure.restrict_pi_pi]

theorem pointFin_preserving_native (c : Point) (l : ℝ) :
    MeasurePreserving OAI.HardSphere.SphericalCoordinates.pointFin
      ((volume : Measure DonorPoint).restrict
        (OAI.HardSphere.SphericalCoordinates.cube (pointTuple c) l))
      (euclideanLaw.restrict (cube c l)) := by
  rw [cube_restrict_eq_pi, realLaw_eq_lebesgue]
  simpa only [pointFin_pointTuple] using
    OAI.HardSphere.SphericalCoordinates.pointFin_preserving_base (pointTuple c) l

def sectorLaw {j : ℕ} (b : Fin j → Point) (l : ℝ) : Measure (Config j) :=
  Measure.pi (fun i => euclideanLaw.restrict (cube (b i) l))

theorem configurationFin_preserving_native {j : ℕ} (b : Fin j → Point) (l : ℝ) :
    MeasurePreserving (OAI.HardSphere.SphericalCoordinates.configurationFin j)
      (Measure.pi (fun i => (volume : Measure DonorPoint).restrict
        (OAI.HardSphere.SphericalCoordinates.cube (pointTuple (b i)) l)))
      (sectorLaw b l) := by
  let : SigmaFinite euclideanLaw := by
    unfold euclideanLaw
    rw [realLaw_eq_lebesgue]
    infer_instance
  exact measurePreserving_pi _ _ (fun i => pointFin_preserving_native (b i) l)

theorem derivative_configurationFin {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ 1 f) (X : Fin j → DonorPoint) (i : Fin j) (q : Fin 3) :
    fderiv ℝ (f ∘ OAI.HardSphere.SphericalCoordinates.configurationFin j) X
      (Pi.single i (![OAI.HardSphere.SphericalCoordinates.axis0,
        OAI.HardSphere.SphericalCoordinates.axis1,
        OAI.HardSphere.SphericalCoordinates.axis2] q)) =
      derivative j f (i, q) (OAI.HardSphere.SphericalCoordinates.configurationFin j X) := by
  have h := (hf.differentiable (by norm_num) _).hasFDerivAt.comp X
    (OAI.HardSphere.SphericalCoordinates.configurationFin j).hasFDerivAt
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply,
    OAI.HardSphere.SphericalCoordinates.configurationFin_single, derivative]

theorem indexGradSq_configurationFin {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ 1 f) (X : Fin j → DonorPoint) (i : Fin j) :
    OAI.HardSphere.SphericalCoordinates.indexGradSq
      (f ∘ OAI.HardSphere.SphericalCoordinates.configurationFin j) i X =
      ∑ q : Fin 3, ‖derivative j f (i, q)
        (OAI.HardSphere.SphericalCoordinates.configurationFin j X)‖ ^ 2 := by
  have h0 := derivative_configurationFin hf X i 0
  have h1 := derivative_configurationFin hf X i 1
  have h2 := derivative_configurationFin hf X i 2
  change fderiv ℝ (f ∘ OAI.HardSphere.SphericalCoordinates.configurationFin j) X
    (Pi.single i OAI.HardSphere.SphericalCoordinates.axis0) = _ at h0
  change fderiv ℝ (f ∘ OAI.HardSphere.SphericalCoordinates.configurationFin j) X
    (Pi.single i OAI.HardSphere.SphericalCoordinates.axis1) = _ at h1
  change fderiv ℝ (f ∘ OAI.HardSphere.SphericalCoordinates.configurationFin j) X
    (Pi.single i OAI.HardSphere.SphericalCoordinates.axis2) = _ at h2
  rw [OAI.HardSphere.SphericalCoordinates.indexGradSq, h0, h1, h2]
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.sum_univ_zero, add_zero, add_assoc]

theorem continuous_derivative {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ 1 f) (p : Direction j) : Continuous (derivative j f p) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem selected_fiber_card {C : Type*} [Fintype C] [DecidableEq C] {j : ℕ}
    (I : Finset (Fin j)) (σ : Fin j → C) (v : C)
    [Fintype {i : {i // i ∈ I} // σ i.val = v}] :
    Fintype.card {i : {i // i ∈ I} // σ i.val = v} =
      (I.filter (fun i => σ i = v)).card := by
  classical
  let e : {i : {i // i ∈ I} // σ i.val = v} ≃
      ↥(I.filter (fun i => σ i = v)) :=
    { toFun := fun i => ⟨i.val.val, Finset.mem_filter.mpr ⟨i.val.property, i.property⟩⟩
      invFun := fun i => ⟨⟨i.val, (Finset.mem_filter.mp i.property).1⟩,
        (Finset.mem_filter.mp i.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem smooth_sector_cell_energy {C : Type*} [Fintype C] [DecidableEq C] {j : ℕ}
    {f : Config j → ℂ} (hf : ContDiff ℝ 1 f) (I : Finset (Fin j))
    {r l : ℝ} (hr : 0 < r) (hl : 0 < l) (b : C → Point) (σ : Fin j → C)
    (hz : ∀ X i k, i ≠ k →
      distance (.container univ) (X i) (X k) ≤ r → f X = 0) :
    (∑ v : C, ENNReal.ofReal (cubeConstant * r / l ^ 3 *
      ((I.filter (fun i => σ i = v)).card : ℝ) *
        (((I.filter (fun i => σ i = v)).card : ℝ) - 1))) *
      (∫⁻ X, ENNReal.ofReal (‖f X‖ ^ 2) ∂sectorLaw (b ∘ σ) l) ≤
      ∑ i ∈ I, ∫⁻ X, ENNReal.ofReal
        (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2) ∂sectorLaw (b ∘ σ) l := by
  classical
  have hF := hf.comp (OAI.HardSphere.SphericalCoordinates.configurationFin j).contDiff
  have h := OAI.HardSphere.SphericalCoordinates.selected_sector_cell_energy
    hF (fun i => i ∈ I) hr hl (pointTuple ∘ b) σ (by
      intro X i k hik hd
      apply hz (OAI.HardSphere.SphericalCoordinates.configurationFin j X) i k hik
      apply Real.sqrt_le_iff.mpr
      refine ⟨hr.le, ?_⟩
      simpa only [OAI.HardSphere.SphericalCoordinates.sqRadius_eq_sum,
        map_sub, Pi.sub_apply,
        OAI.HardSphere.SphericalCoordinates.configurationFin_apply] using hd)
  simp only [selected_fiber_card] at h
  have hp := configurationFin_preserving_native (b ∘ σ) l
  dsimp only [Function.comp_apply] at h
  have hn : (∫⁻ X, ENNReal.ofReal
      (‖f (OAI.HardSphere.SphericalCoordinates.configurationFin j X)‖ ^ 2)
      ∂Measure.pi (fun i => (volume : Measure DonorPoint).restrict
        (OAI.HardSphere.SphericalCoordinates.cube (pointTuple (b (σ i))) l))) =
      ∫⁻ X, ENNReal.ofReal (‖f X‖ ^ 2) ∂sectorLaw (b ∘ σ) l :=
    hp.lintegral_comp ((hf.continuous.norm.pow 2).measurable.ennreal_ofReal)
  rw [hn] at h
  have hgrad (i : Fin j) :
      (∫⁻ X, ENNReal.ofReal (OAI.HardSphere.SphericalCoordinates.indexGradSq
        (f ∘ OAI.HardSphere.SphericalCoordinates.configurationFin j) i X)
        ∂Measure.pi (fun i => (volume : Measure DonorPoint).restrict
          (OAI.HardSphere.SphericalCoordinates.cube (pointTuple (b (σ i))) l))) =
      ∫⁻ X, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂sectorLaw (b ∘ σ) l := by
    simp_rw [indexGradSq_configurationFin hf]
    have hm : Measurable (fun X => ∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2) := by
      apply Finset.measurable_sum
      intro q hq
      exact ((continuous_derivative hf (i, q)).norm.pow 2).measurable
    exact hp.lintegral_comp hm.ennreal_ofReal
  simp_rw [hgrad] at h
  exact h.trans_eq (Finset.sum_subtype I (fun _ => Iff.rfl)
    (fun i => ∫⁻ X, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
      ∂sectorLaw (b ∘ σ) l)).symm

end SFLean.Full.W.THW045
