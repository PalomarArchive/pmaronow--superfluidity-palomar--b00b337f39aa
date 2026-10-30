module

public import SFLean.W.AFD27.PureIMS
public import SFLean.W.THW023.StateLaw
public import SFLean.W.THW025.RetainedMarginal

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD27
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem maskCost_spectral_summable {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} {r : ℝ} {σ : State g J}
    (hσ : stateValid r univ σ) :
    Summable (fun k => σ.weight k *
      ∫ X, particleSum (maskCost m) X * ‖(σ.vector k).1 X‖^2 ∂configLaw g J) := by
  obtain ⟨C, hC, hbound⟩ := maskCost_particle_bound (J := J) hm
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hσ.1 k)
      (integral_nonneg (fun X => mul_nonneg (hbound X).1 (sq_nonneg _))))
    (f := fun k => C * σ.weight k)
  · intro k
    have he : (∫ X, particleSum (maskCost m) X * ‖(σ.vector k).1 X‖^2
        ∂configLaw g J) ≤ C * ‖(σ.vector k).1‖^2 := by
      rw [← THW023.scalar_norm_sq_integral, ← integral_const_mul]
      exact integral_mono (maskCost_weight_integrable hm _)
        (((Lp.memLp _).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul C)
        (fun X => mul_le_mul_of_nonneg_right (hbound X).2 (sq_nonneg _))
    calc
      _ ≤ σ.weight k * (C * ‖(σ.vector k).1‖^2) :=
        mul_le_mul_of_nonneg_left he (hσ.1 k)
      _ = C * σ.weight k := by
        rw [mul_left_comm, THW025.weight_mul_norm_sq (THW025.stateValid_spectralStateValid hσ)]
  · exact hσ.2.1.summable.mul_left C

theorem mixed_color_summable {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} {r : ℝ} {σ : State g J}
    (hσ : stateValid r univ σ) (hk : finiteKinetic σ) :
    Summable (fun k => σ.weight k *
      ∑ s : Finset (Fin J), kinetic (colorJet hm s (σ.vector k))) := by
  simp_rw [pure_color_ims hm, mul_add]
  exact hk.add (maskCost_spectral_summable hm hσ)

theorem weighted_color_summable {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} {r : ℝ} {σ : State g J}
    (hσ : stateValid r univ σ) (hk : finiteKinetic σ) (s : Finset (Fin J)) :
    Summable (fun k => σ.weight k * kinetic (colorJet hm s (σ.vector k))) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hσ.1 k) (kinetic_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun t _ => kinetic_nonneg (colorJet hm t (σ.vector k)))
        (Finset.mem_univ s)) (hσ.1 k))
  exact mixed_color_summable hm hσ hk

theorem mixed_color_ims {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} {r : ℝ} {σ : State g J}
    (hσ : stateValid r univ σ) (hk : finiteKinetic σ) :
    (∑' k, σ.weight k * ∑ s : Finset (Fin J), kinetic (colorJet hm s (σ.vector k))) =
      stateKinetic σ + expect σ (particleSum (maskCost m)) := by
  have he := (THW023.StateLawStatement_holds g r J univ σ hσ).2
    (particleSum (maskCost m)) (maskCost_particle_measurable m)
    (by
      obtain ⟨C, _, hC⟩ := maskCost_particle_bound (J := J) hm
      exact ⟨C, fun X => by simpa only [abs_of_nonneg (hC X).1] using (hC X).2⟩)
  simp_rw [pure_color_ims hm, mul_add]
  rw [hk.tsum_add (maskCost_spectral_summable hm hσ), ← he.2]
  rfl

end SFLean.Full.W.AFD27
