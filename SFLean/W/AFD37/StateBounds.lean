module

public import SFLean.Full.Contrib.AFD.Penalty
public import SFLean.W.THW023.StateLaw
public import SFLean.W.THW045.Counts
public import SFLean.W.THW046.NearCount
public import SFLean.W.THW051.TorusOrbital
public import SFLean.W.THW005.MinmaxUpper

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD37
open Thermal.Energy Thermal.Spatial

theorem formDomain_enlarge {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {u : Jet g j} (hu : u ∈ formDomain g r j O true) :
    u ∈ formDomain g r j univ false := by
  apply closure_mono (s := smoothCore g r j O true) (t := smoothCore g r j univ false) ?_ hu
  rintro v ⟨f, hf, hp, hc, hs, _, hfl, hfd, hv⟩
  refine ⟨f, hf, hp, hc, ?_, by simp, hfl, hfd, hv⟩
  intro X hX
  obtain ⟨hregion, hdist⟩ := hs hX
  exact ⟨fun i => ⟨(hregion i).1, mem_univ _⟩, hdist⟩

theorem selectedKinetic_univ {g : Geometry} {j : ℕ} (u : Jet g j) :
    selectedKinetic Finset.univ u = kinetic u := by
  simp [selectedKinetic, kinetic, Fintype.sum_prod_type]

theorem stateKinetic_nonneg {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) : 0 ≤ stateKinetic σ :=
  tsum_nonneg fun k => mul_nonneg (hσ.1 k) (kinetic_nonneg _)

theorem state_energy_bound {g : Geometry} {j : ℕ} {r c : ℝ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) (hk : finiteKinetic σ) (hc : 0 ≤ c)
    (f : Config j → ℝ) (hf : Measurable f) (hb : ∃ M, ∀ X, |f X| ≤ M)
    (hn : ∀ X, 0 ≤ f X)
    (he : ∀ u : Jet g j, u ∈ formDomain g r j univ false →
      c * vectorExpect u f ≤ kinetic u) : c * expect σ f ≤ stateKinetic σ := by
  have hlaw := (THW023.StateLawStatement_holds g r j O σ hσ).2 f hf hb
  have ht (k : ℕ) : c * (σ.weight k * vectorExpect (σ.vector k) f) ≤
      σ.weight k * kinetic (σ.vector k) := by
    by_cases hw : 0 < σ.weight k
    · have h := mul_le_mul_of_nonneg_left
        (he _ (formDomain_enlarge (hσ.2.2.1 k hw).1)) (hσ.1 k)
      nlinarith only [h]
    · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hw) (hσ.1 k)
      simp [hz]
  have hn' (k : ℕ) : 0 ≤ c * (σ.weight k * vectorExpect (σ.vector k) f) :=
    mul_nonneg hc (mul_nonneg (hσ.1 k)
      (integral_nonneg fun X => mul_nonneg (hn X) (sq_nonneg _)))
  have hs := Summable.of_nonneg_of_le hn' ht hk
  calc
    c * expect σ f = ∑' k, c * (σ.weight k * vectorExpect (σ.vector k) f) := by
      rw [hlaw.2, tsum_mul_left]
      rfl
    _ ≤ stateKinetic σ := hs.tsum_le_tsum ht hk

theorem cell_state_bound (hcell : CellEnergyStatement) {g : Geometry}
    (hg : geometryValid g) {j : ℕ} {r : ℝ} {O : Set Point} {σ : State g j}
    (hr : 0 < r) (hσ : stateValid r O σ) (hk : finiteKinetic σ) :
    cubeConstant * r * expect σ (pairCount g Finset.univ) ≤ stateKinetic σ := by
  apply state_energy_bound hσ hk (by unfold cubeConstant; positivity)
    _ (THW045.measurable_pairCount g Finset.univ)
    ⟨(j : ℝ)^2, fun X => by
      rw [abs_of_nonneg (THW045.pairCount_nonneg _ _ _)]
      simpa using THW045.pairCount_le_card_sq g Finset.univ X⟩
    (THW045.pairCount_nonneg g Finset.univ)
  intro u hu
  simpa only [selectedKinetic_univ] using (hcell g hg r j Finset.univ u hr hu).2

theorem near_state_bound (hnear : NearEnergyStatement) {g : Geometry}
    (hg : geometryValid g) {j : ℕ} {r s : ℝ} {O : Set Point} {σ : State g j}
    (hr : 0 < r) (hrs : r < s) (hs : s < 1)
    (hσ : stateValid r O σ) (hk : finiteKinetic σ) :
    nearConstant * r / s^3 * expect σ (fun X => (nearCount g Finset.univ s X : ℝ)) ≤
      stateKinetic σ := by
  have hs0 : 0 < s := hr.trans hrs
  apply state_energy_bound hσ hk (by unfold nearConstant; positivity)
    (fun X => (nearCount g Finset.univ s X : ℝ))
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (THW046.measurable_nearCount g Finset.univ s))
    ⟨(j : ℝ), fun X => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (show nearCount g Finset.univ s X ≤ j by
        simpa using THW046.nearCount_le_card g Finset.univ s X)⟩
    (fun _ => Nat.cast_nonneg _)
  intro u hu
  simpa only [selectedKinetic_univ] using (hnear g hg r s j Finset.univ u hr hrs hs hu).2

theorem smallField_expect {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g j} (hσ : stateValid r O σ) {W : Point → ℝ} (hW : smallField W) :
    Integrable (particleSum W) (positionLaw σ) ∧ expect σ (particleSum W) ≤ (j : ℝ) := by
  have hbounds := THW005.particleSum_bounds hW.2 (j := j)
  have hlaw := THW023.StateLawStatement_holds g r j O σ hσ
  have := hlaw.1
  have hi := (hlaw.2 (particleSum W) (THW005.particleSum_measurable hW.1)
    ⟨j, fun X => by simpa [abs_of_nonneg (hbounds X).1] using (hbounds X).2⟩).1
  refine ⟨hi, ?_⟩
  calc
    expect σ (particleSum W) ≤ ∫ _X, (j : ℝ) ∂positionLaw σ :=
      integral_mono hi (integrable_const _) (fun X => by simpa using (hbounds X).2)
    _ = _ := by simp

theorem region_finite (g : Geometry) (hg : geometryValid g) (O : Set Point) :
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ :=
  ne_top_of_le_ne_top (THW051.geometry_measure_of_valid g hg).1
    (measure_mono inter_subset_left)

theorem scale_coefficient (p : Parameters) (b : ℝ) (hD : 0 < density p) :
    radius p / (scale p b)^3 = p.alpha * b⁻¹^3 := by
  have hpow : (Real.rpow (density p) (-1/3 : ℝ))^3 = (density p)⁻¹ := by
    simpa only [show (-1/3 : ℝ)*(3 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one, Real.rpow_eq_pow] using
      (Real.rpow_mul_natCast hD.le (-1/3 : ℝ) 3).symm
  rw [scale, mul_pow, hpow, radius]
  field_simp [ne_of_gt hD]

end SFLean.Full.W.AFD37
