module

public import SFLean.Full.Contrib.ACAL50.Retention
public import SFLean.W.THW023.StateLaw
public import SFLean.W.THW005.FormPair
public import SFLean.W.THW045.Counts
public import SFLean.W.THW046.NearCount

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.ACAL50
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem formDomain_region_mono {g : Geometry} {r : ℝ} {j : ℕ}
    {O P : Set Point} {b : Bool} (hOP : O ⊆ P) :
    formDomain g r j O b ⊆ formDomain g r j P b := by
  apply closure_mono
  rintro u ⟨f, hc, hp, hk, hs, hb, hf, hd, hu⟩
  refine ⟨f, hc, hp, hk, ?_, hb, hf, hd, hu⟩
  intro X hX
  obtain ⟨hpos, hdist⟩ := hs hX
  exact ⟨fun i => ⟨(hpos i).1, hOP (hpos i).2⟩, hdist⟩

theorem stateValid_region_mono {g : Geometry} {r : ℝ} {j : ℕ}
    {O P : Set Point} {σ : State g j} (hOP : O ⊆ P) (hσ : stateValid r O σ) :
    stateValid r P σ := by
  exact ⟨hσ.1, hσ.2.1, fun k hk =>
    ⟨formDomain_region_mono hOP (hσ.2.2.1 k hk).1, (hσ.2.2.1 k hk).2⟩, hσ.2.2.2⟩

theorem stateKinetic_nonneg {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) : 0 ≤ stateKinetic σ :=
  tsum_nonneg fun k => mul_nonneg (hσ.1 k) (kinetic_nonneg _)

theorem bounded_observable_hasSum {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ)
    {f : Config j → ℝ} {M : ℝ} (hf : Measurable f)
    (hb : ∀ X, 0 ≤ f X ∧ f X ≤ M) :
    Integrable f (positionLaw σ) ∧
      HasSum (fun k => σ.weight k * vectorExpect (σ.vector k) f) (expect σ f) := by
  have he := (SFLean.Full.W.THW023.StateLawStatement_holds g r j O σ hσ).2 f hf
    ⟨M, fun X => by rw [abs_of_nonneg (hb X).1]; exact (hb X).2⟩
  refine ⟨he.1, ?_⟩
  have hs : Summable (fun k => σ.weight k * vectorExpect (σ.vector k) f) := by
    apply Summable.of_nonneg_of_le
      (fun k => mul_nonneg (hσ.1 k) (integral_nonneg fun X =>
        mul_nonneg (hb X).1 (sq_nonneg _))) _ (hσ.2.1.summable.mul_right M)
    intro k
    by_cases hk : 0 < σ.weight k
    · have hv : vectorExpect (σ.vector k) f ≤ M := by
        calc
          _ ≤ ∫ X, M * ‖(σ.vector k).1 X‖ ^ 2 ∂configLaw g j := by
            apply integral_mono
            · exact ((Lp.memLp _).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).bdd_mul
                hf.aestronglyMeasurable (ae_of_all _ fun X => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hb X).1]; exact (hb X).2)
            · exact ((Lp.memLp _).integrable_norm_pow
                (by norm_num : (2 : ℕ) ≠ 0)).const_mul M
            · intro X
              exact mul_le_mul_of_nonneg_right (hb X).2 (sq_nonneg _)
          _ = M := by
            rw [integral_const_mul, SFLean.Full.W.THW023.scalar_norm_sq_integral,
              (hσ.2.2.1 k hk).2]
            ring
      exact mul_le_mul_of_nonneg_left hv (hσ.1 k)
    · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
      simp [hz]
  exact he.2.symm ▸ hs.hasSum

theorem state_observable_energy {g : Geometry} {j : ℕ} {r c M : ℝ}
    {σ : State g j} (hσ : stateValid r univ σ) (hk : finiteKinetic σ)
    {f : Config j → ℝ} (hf : Measurable f) (hb : ∀ X, 0 ≤ f X ∧ f X ≤ M)
    (he : ∀ k, 0 < σ.weight k → c * vectorExpect (σ.vector k) f ≤ kinetic (σ.vector k)) :
    c * expect σ f ≤ stateKinetic σ := by
  have hs := (bounded_observable_hasSum hσ hf hb).2.mul_left c
  apply hasSum_le _ hs hk.hasSum
  intro k
  by_cases hpos : 0 < σ.weight k
  · have h := mul_le_mul_of_nonneg_left (he k hpos) (hσ.1 k)
    nlinarith only [h]
  · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hpos) (hσ.1 k)
    simp [hz]

theorem selectedKinetic_univ {g : Geometry} {j : ℕ} (u : Jet g j) :
    selectedKinetic Finset.univ u = kinetic u := by
  simp only [selectedKinetic, kinetic, Direction, Fintype.sum_prod_type]

theorem state_cell_energy {g : Geometry} {j : ℕ} {r : ℝ}
    (hg : geometryValid g) (hr : 0 < r) (he : CellEnergyStatement)
    {σ : State g j} (hσ : stateValid r univ σ) (hk : finiteKinetic σ) :
    cubeConstant * r * expect σ (pairCount g Finset.univ) ≤ stateKinetic σ := by
  apply state_observable_energy hσ hk (SFLean.Full.W.THW045.measurable_pairCount g Finset.univ)
    (fun X => ⟨SFLean.Full.W.THW045.pairCount_nonneg g Finset.univ X,
      SFLean.Full.W.THW045.pairCount_le_card_sq g Finset.univ X⟩)
  intro k hpos
  simpa only [selectedKinetic_univ] using
    (he g hg r j Finset.univ (σ.vector k) hr
      (bosonicDomain_subset_labelled g r j univ (hσ.2.2.1 k hpos).1)).2

theorem state_near_energy {g : Geometry} {j : ℕ} {r s : ℝ}
    (hg : geometryValid g) (hr : 0 < r) (hrs : r < s) (hs : s < 1)
    (he : NearEnergyStatement)
    {σ : State g j} (hσ : stateValid r univ σ) (hk : finiteKinetic σ) :
    nearConstant * r / s^3 * expect σ (fun X => (nearCount g Finset.univ s X : ℝ)) ≤
      stateKinetic σ := by
  have hmeas : Measurable (fun X : Config j => (nearCount g Finset.univ s X : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (SFLean.Full.W.THW046.measurable_nearCount g Finset.univ s)
  apply state_observable_energy (f := fun X => (nearCount g Finset.univ s X : ℝ))
    (M := ((Finset.univ : Finset (Fin j)).card : ℝ)) hσ hk hmeas
    (fun X => ⟨by positivity, by exact_mod_cast
      SFLean.Full.W.THW046.nearCount_le_card g Finset.univ s X⟩)
  intro k hpos
  simpa only [selectedKinetic_univ] using
    (he g hg r s j Finset.univ (σ.vector k) hr hrs hs
      (bosonicDomain_subset_labelled g r j univ (hσ.2.2.1 k hpos).1)).2

theorem state_smallField {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) {W : Point → ℝ} (hW : smallField W) :
    Integrable (particleSum W) (positionLaw σ) ∧ expect σ (particleSum W) ≤ (j : ℝ) := by
  have hb := SFLean.Full.W.THW005.particleSum_bounds hW.2 (j := j)
  have hi := (bounded_observable_hasSum hσ
    (SFLean.Full.W.THW005.particleSum_measurable hW.1) (fun X => by simpa using hb X)).1
  have : IsProbabilityMeasure (positionLaw σ) :=
    SFLean.Full.W.THW023.positionLaw_probability σ hσ
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ _X, (j : ℝ) ∂positionLaw σ :=
      integral_mono hi (integrable_const _) fun X => by simpa using (hb X).2
    _ = _ := by simp

end SFLean.Full.W.ACAL50
