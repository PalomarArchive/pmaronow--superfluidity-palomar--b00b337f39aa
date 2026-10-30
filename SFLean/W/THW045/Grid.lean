module

public import SFLean.W.THW045.Sector

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW045

open SFLean.Full.Thermal.Energy

def cellBase (v : Site) : Point := fun c => (v c : ℝ) - 1 / 2

def gridSector {j : ℕ} (σ : Fin j → Site) : Set (Config j) :=
  {X | ∀ i, cellIndex (.container univ) (X i) = σ i}

theorem cell_fiber_eq_pi (v : Site) :
    {x : Point | cellIndex (.container univ) x = v} =
      univ.pi (fun c => Ico (cellBase v c) (cellBase v c + 1)) := by
  ext x
  change (fun c => ⌊x c + 1 / 2⌋) = v ↔ _
  rw [funext_iff]
  simp only [Set.mem_univ_pi, Set.mem_Ico]
  apply forall_congr'
  intro c
  rw [Int.floor_eq_iff]
  dsimp [cellBase]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem gridSector_eq_pi {j : ℕ} (σ : Fin j → Site) :
    gridSector σ = univ.pi (fun i =>
      univ.pi (fun c => Ico (cellBase (σ i) c) (cellBase (σ i) c + 1))) := by
  simp only [gridSector, ← cell_fiber_eq_pi]
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]

theorem gridSector_restrict {U : Set Point} {j : ℕ} (σ : Fin j → Site) :
    (configLaw (.container U) j).restrict (gridSector σ) =
      sectorLaw (cellBase ∘ σ) 1 := by
  rw [gridSector_eq_pi]
  unfold configLaw pointLaw sectorLaw euclideanLaw
  rw [realLaw_eq_lebesgue, Measure.restrict_pi_pi]
  congr 1
  funext i
  rw [Measure.restrict_pi_pi]
  have hc := cube_restrict_eq_pi ((cellBase ∘ σ) i) 1
  simp only [euclideanLaw, realLaw_eq_lebesgue] at hc
  rw [hc]
  simp only [Function.comp_apply, restrict_Ico_eq_restrict_Icc]

theorem measurableSet_gridSector {j : ℕ} (σ : Fin j → Site) :
    MeasurableSet (gridSector σ) := by
  change MeasurableSet {X : Config j | ∀ i,
    cellIndex (.container univ) (X i) = σ i}
  simpa only [Set.ofPred_forall, Function.comp_apply] using
    MeasurableSet.iInter (fun i : Fin j =>
    measurableSet_eq_fun
      ((measurable_cellIndex (.container univ)).comp (measurable_pi_apply i))
      (measurable_const (a := σ i)))

theorem sum_grid_sectorLaw (U : Set Point) (j : ℕ) :
    Measure.sum (fun σ : Fin j → Site => sectorLaw (cellBase ∘ σ) 1) =
      configLaw (.container U) j := by
  have hd : Pairwise (fun σ τ : Fin j → Site => Disjoint (gridSector σ) (gridSector τ)) := by
    intro σ τ hστ
    apply Set.disjoint_left.mpr
    intro X hσ hτ
    exact hστ (funext fun i => (hσ i).symm.trans (hτ i))
  have hu : (⋃ σ : Fin j → Site, gridSector σ) = univ := by
    ext X
    simp only [Set.mem_iUnion, gridSector, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i => cellIndex (.container univ) (X i), fun _ => rfl⟩
  have h := Measure.restrict_iUnion (μ := configLaw (.container U) j)
    hd measurableSet_gridSector
  rw [hu, Measure.restrict_univ] at h
  simpa only [gridSector_restrict] using h.symm

theorem ae_gridSector {j : ℕ} (σ : Fin j → Site) :
    ∀ᵐ X ∂sectorLaw (cellBase ∘ σ) 1, X ∈ gridSector σ := by
  rw [← gridSector_restrict (U := univ)]
  exact ae_restrict_mem (measurableSet_gridSector σ)

theorem pairCount_eq_on_gridSector {U : Set Point} {j : ℕ}
    (I : Finset (Fin j)) (σ : Fin j → Site) {X : Config j}
    (hX : X ∈ gridSector σ) :
    pairCount (.container U) I X =
      ∑ i ∈ I, (((I.filter (fun k => σ k = σ i)).card : ℝ) - 1) := by
  classical
  rw [pairCount_eq_sum_labels]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [cellCount]
  congr 3
  exact Finset.filter_congr fun k hk => by
    change cellIndex (.container univ) (X k) = cellIndex (.container univ) (X i) ↔ _
    rw [hX k, hX i]

theorem count_pair_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hn)

theorem sum_pair_terms_eq {C : Type*} [Fintype C] [DecidableEq C] {j : ℕ}
    (I : Finset (Fin j)) (σ : Fin j → C) :
    (∑ v : C, ((I.filter (fun i => σ i = v)).card : ℝ) *
      (((I.filter (fun i => σ i = v)).card : ℝ) - 1)) =
      ∑ i ∈ I, (((I.filter (fun k => σ k = σ i)).card : ℝ) - 1) := by
  classical
  calc
    _ = ∑ v : C, ∑ i ∈ I.filter (fun i => σ i = v),
        (((I.filter (fun k => σ k = v)).card : ℝ) - 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ v : C, ∑ i ∈ I.filter (fun i => σ i = v),
        (((I.filter (fun k => σ k = σ i)).card : ℝ) - 1) := by
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

theorem finite_cell_coefficient {C : Type*} [Fintype C] [DecidableEq C] {j : ℕ}
    (I : Finset (Fin j)) (σ : Fin j → C) {r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) :
    (∑ v : C, ENNReal.ofReal (cubeConstant * r / l ^ 3 *
      ((I.filter (fun i => σ i = v)).card : ℝ) *
        (((I.filter (fun i => σ i = v)).card : ℝ) - 1))) =
      ENNReal.ofReal (cubeConstant * r / l ^ 3 *
        ∑ i ∈ I, (((I.filter (fun k => σ k = σ i)).card : ℝ) - 1)) := by
  classical
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    rw [← sum_pair_terms_eq I σ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  · intro v hv
    exact OAI.HardSphere.cube_energy_coefficient_nonneg _ hr hl

theorem smooth_gridSector_cell_energy {U : Set Point} {j : ℕ}
    {f : Config j → ℂ} (hf : ContDiff ℝ 1 f) (I : Finset (Fin j)) {r : ℝ}
    (hr : 0 < r) (σ : Fin j → Site)
    (hz : ∀ X i k, i ≠ k →
      distance (.container univ) (X i) (X k) ≤ r → f X = 0) :
    (∫⁻ X, ENNReal.ofReal (cubeConstant * r * pairCount (.container U) I X) *
      ENNReal.ofReal (‖f X‖ ^ 2) ∂sectorLaw (cellBase ∘ σ) 1) ≤
      ∑ i ∈ I, ∫⁻ X, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂sectorLaw (cellBase ∘ σ) 1 := by
  classical
  let S := Finset.univ.image σ
  let τ : Fin j → ↥S := fun i => ⟨σ i, Finset.mem_image_of_mem σ (Finset.mem_univ i)⟩
  have h := smooth_sector_cell_energy hf I hr (by norm_num : (0 : ℝ) < 1)
    (fun v : ↥S => cellBase v.val) τ hz
  rw [finite_cell_coefficient I τ hr.le (by norm_num : (0 : ℝ) ≤ 1)] at h
  simp only [one_pow, div_one] at h
  have h' : ENNReal.ofReal (cubeConstant * r *
      ∑ i ∈ I, (((I.filter (fun k => σ k = σ i)).card : ℝ) - 1)) *
      (∫⁻ X, ENNReal.ofReal (‖f X‖ ^ 2) ∂sectorLaw (cellBase ∘ σ) 1) ≤
      ∑ i ∈ I, ∫⁻ X, ENNReal.ofReal (∑ q : Fin 3, ‖derivative j f (i, q) X‖ ^ 2)
        ∂sectorLaw (cellBase ∘ σ) 1 := by
    simpa only [τ, Subtype.mk.injEq, Function.comp_def] using h
  calc
    _ = ENNReal.ofReal (cubeConstant * r *
        ∑ i ∈ I, (((I.filter (fun k => σ k = σ i)).card : ℝ) - 1)) *
        (∫⁻ X, ENNReal.ofReal (‖f X‖ ^ 2) ∂sectorLaw (cellBase ∘ σ) 1) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [ae_gridSector σ] with X hX
      rw [pairCount_eq_on_gridSector I σ hX]
    _ ≤ _ := h'

end SFLean.Full.W.THW045
