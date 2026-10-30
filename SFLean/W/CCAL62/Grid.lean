module

public import SFLean.W.CCAL62.Counts
public import SFLean.W.THW045.Grid

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL62

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL
open SFLean.Full.W.THW045 (sectorLaw)

def gridBase (l : ℝ) (v : Site) : Point := fun c => (v c : ℝ) * l

def scaledSector {j : ℕ} (l : ℝ) (σ : Fin j → Site) : Set (Config j) :=
  {X | ∀ i, gridIndex l (X i) = σ i}

theorem gridIndex_fiber_eq_pi {l : ℝ} (hl : 0 < l) (v : Site) :
    {x : Point | gridIndex l x = v} =
      univ.pi (fun c => Ico (gridBase l v c) (gridBase l v c + l)) := by
  ext x
  change (fun c => ⌊x c / l⌋) = v ↔ _
  rw [funext_iff]
  simp only [Set.mem_univ_pi, Set.mem_Ico]
  apply forall_congr'
  intro c
  rw [Int.floor_eq_iff, le_div_iff₀ hl, div_lt_iff₀ hl]
  dsimp [gridBase]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem scaledSector_eq_pi {j : ℕ} {l : ℝ} (hl : 0 < l) (σ : Fin j → Site) :
    scaledSector l σ = univ.pi (fun i =>
      univ.pi (fun c => Ico (gridBase l (σ i) c) (gridBase l (σ i) c + l))) := by
  simp only [scaledSector, ← gridIndex_fiber_eq_pi hl]
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]

theorem scaledSector_restrict {U : Set Point} {j : ℕ} {l : ℝ}
    (hl : 0 < l) (σ : Fin j → Site) :
    (configLaw (.container U) j).restrict (scaledSector l σ) =
      sectorLaw (gridBase l ∘ σ) l := by
  rw [scaledSector_eq_pi hl]
  unfold configLaw pointLaw sectorLaw euclideanLaw
  rw [THW045.realLaw_eq_lebesgue, Measure.restrict_pi_pi]
  congr 1
  funext i
  rw [Measure.restrict_pi_pi]
  have hc := THW045.cube_restrict_eq_pi ((gridBase l ∘ σ) i) l
  simp only [euclideanLaw, THW045.realLaw_eq_lebesgue] at hc
  rw [hc]
  simp only [Function.comp_apply, restrict_Ico_eq_restrict_Icc]

theorem measurableSet_scaledSector {j : ℕ} (l : ℝ) (σ : Fin j → Site) :
    MeasurableSet (scaledSector l σ) := by
  change MeasurableSet {X : Config j | ∀ i, gridIndex l (X i) = σ i}
  simpa only [Set.ofPred_forall, Function.comp_apply] using
    MeasurableSet.iInter (fun i : Fin j =>
      measurableSet_eq_fun ((measurable_gridIndex l).comp (measurable_pi_apply i))
        (measurable_const (a := σ i)))

theorem sum_scaled_sectorLaw (U : Set Point) (j : ℕ) {l : ℝ} (hl : 0 < l) :
    Measure.sum (fun σ : Fin j → Site => sectorLaw (gridBase l ∘ σ) l) =
      configLaw (.container U) j := by
  have hd : Pairwise (fun σ τ : Fin j → Site =>
      Disjoint (scaledSector l σ) (scaledSector l τ)) := by
    intro σ τ hστ
    apply Set.disjoint_left.mpr
    intro X hσ hτ
    exact hστ (funext fun i => (hσ i).symm.trans (hτ i))
  have hu : (⋃ σ : Fin j → Site, scaledSector l σ) = univ := by
    ext X
    simp only [Set.mem_iUnion, scaledSector, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i => gridIndex l (X i), fun _ => rfl⟩
  have h := Measure.restrict_iUnion (μ := configLaw (.container U) j)
    hd (measurableSet_scaledSector l)
  rw [hu, Measure.restrict_univ] at h
  simpa only [scaledSector_restrict hl] using h.symm

theorem ae_scaledSector {j : ℕ} {l : ℝ} (hl : 0 < l) (σ : Fin j → Site) :
    ∀ᵐ X ∂sectorLaw (gridBase l ∘ σ) l, X ∈ scaledSector l σ := by
  rw [← scaledSector_restrict (U := univ) hl]
  exact ae_restrict_mem (measurableSet_scaledSector l σ)

theorem gridPairs_eq_on_scaledSector {j : ℕ} (l : ℝ)
    (I : Finset (Fin j)) (σ : Fin j → Site) {X : Config j}
    (hX : X ∈ scaledSector l σ) :
    gridPairs l I X =
      ∑ i ∈ I, (((I.filter (fun k => σ k = σ i)).card : ℝ) - 1) := by
  classical
  rw [gridPairs_eq_sum_labels]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [gridCount]
  congr 3
  exact Finset.filter_congr fun k hk => by rw [hX k, hX i]

theorem smooth_scaledSector_energy {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ 1 f) (I : Finset (Fin j)) {r l : ℝ}
    (hr : 0 < r) (hl : 0 < l) (σ : Fin j → Site)
    (hz : ∀ X i k, i ≠ k →
      distance (.container univ) (X i) (X k) ≤ r → f X = 0) :
    (∫⁻ X, ENNReal.ofReal (cubeConstant * r / l ^ 3 * gridPairs l I X) *
      ENNReal.ofReal (‖f X‖ ^ 2) ∂sectorLaw (gridBase l ∘ σ) l) ≤
      ∑ i ∈ I, ∫⁻ X, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂sectorLaw (gridBase l ∘ σ) l := by
  classical
  let S := Finset.univ.image σ
  let τ : Fin j → ↥S := fun i => ⟨σ i, Finset.mem_image_of_mem σ (Finset.mem_univ i)⟩
  have h := THW045.smooth_sector_cell_energy hf I hr hl
    (fun v : ↥S => gridBase l v.val) τ hz
  rw [THW045.finite_cell_coefficient I τ hr.le hl.le] at h
  have h' : ENNReal.ofReal (cubeConstant * r / l ^ 3 *
      ∑ i ∈ I, (((I.filter (fun k => σ k = σ i)).card : ℝ) - 1)) *
      (∫⁻ X, ENNReal.ofReal (‖f X‖ ^ 2) ∂sectorLaw (gridBase l ∘ σ) l) ≤
      ∑ i ∈ I, ∫⁻ X, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂sectorLaw (gridBase l ∘ σ) l := by
    simpa only [τ, Subtype.mk.injEq, Function.comp_def] using h
  calc
    _ = ENNReal.ofReal (cubeConstant * r / l ^ 3 *
        ∑ i ∈ I, (((I.filter (fun k => σ k = σ i)).card : ℝ) - 1)) *
        (∫⁻ X, ENNReal.ofReal (‖f X‖ ^ 2) ∂sectorLaw (gridBase l ∘ σ) l) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [ae_scaledSector hl σ] with X hX
      rw [gridPairs_eq_on_scaledSector l I σ hX]
    _ ≤ _ := h'

theorem smooth_grid_energy_lintegral {U : Set Point} {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ 1 f) (I : Finset (Fin j)) {r l : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hz : ∀ X i k, i ≠ k →
      distance (.container univ) (X i) (X k) ≤ r → f X = 0) :
    (∫⁻ X, ENNReal.ofReal (cubeConstant * r / l ^ 3 * gridPairs l I X) *
      ENNReal.ofReal (‖f X‖ ^ 2) ∂configLaw (.container U) j) ≤
      ∫⁻ X, ∑ i ∈ I, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂configLaw (.container U) j := by
  have hm (i : Fin j) : Measurable (fun X => ENNReal.ofReal
      (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)) := by
    apply Measurable.ennreal_ofReal
    apply Finset.measurable_sum
    intro q hq
    exact ((THW045.continuous_derivative hf (i, q)).norm.pow 2).measurable
  rw [← sum_scaled_sectorLaw U j hl, lintegral_sum_measure, lintegral_sum_measure]
  apply ENNReal.tsum_le_tsum
  intro σ
  exact (smooth_scaledSector_energy hf I hr hl σ hz).trans_eq
    (lintegral_finsetSum I (fun i hi => hm i)).symm

end SFLean.Full.W.CCAL62
