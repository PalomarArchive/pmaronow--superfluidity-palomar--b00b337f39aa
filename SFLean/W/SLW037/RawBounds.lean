module

public import SFLean.W.SLW037.ProductMoments

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW037
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

lemma measurable_rawSlab (G : Gas N X) (s : Duration)
    (hbridge : Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2))
    (hsurv : MeasurableSet G.survival) : Measurable (rawSlab G s) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [rawSlab, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply_of_countable, tsum_fintype]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  have hmap : Measurable (fun x : SlabPath N X => ((⟨π, π.bijective⟩ : PermCode N), x)) :=
    measurable_const.prodMk measurable_id
  simp_rw [Measure.map_apply hmap hE, Measure.restrict_apply (hmap hE)]
  have hp : Measurable (fun c : Config N X × Config N X =>
      (c.1, fun i => c.2 (π i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (π i)).comp measurable_snd)
  exact (Measure.measurable_coe ((hmap hE).inter hsurv)).comp
    (hbridge.comp hp)

def permutationBound (N : ℕ) (B : ℝ≥0∞) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∑ _π : Equiv.Perm (Fin N), B

lemma permutationBound_lt_top (N : ℕ) {B : ℝ≥0∞} (hB : B < ⊤) :
    permutationBound N B < ⊤ := by
  apply ENNReal.mul_lt_top
  · exact ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.factorial_pos N)
  · exact ENNReal.sum_lt_top.mpr fun _ _ => hB

lemma rawSlab_mass_bound (G : Gas N X) (s : Duration) {B : ℝ≥0∞}
    (hB : ∀ Y Z, G.bridge s Y Z univ ≤ B) (c : Config N X × Config N X) :
    kernelMass G s c ≤ permutationBound N B := by
  unfold kernelMass rawSlab permutationBound
  rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply_of_countable, tsum_fintype]
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum
  intro π _
  have hp : Measurable (fun x : SlabPath N X => ((⟨π,π.bijective⟩ : PermCode N),x)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_apply hp MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  exact (measure_mono (subset_univ _)).trans (hB _ _)

lemma rawSlab_moment_bound (G : Gas N X) (s : Duration)
    (hpiece : Measurable G.piece) (Y Z : Config N X) {B : ℝ≥0∞}
    (hB : ∀ π : Equiv.Perm (Fin N),
      (∫⁻ x, ENNReal.ofReal (‖G.piece (⟨π,π.bijective⟩,x)‖ ^ 2)
        ∂G.bridge s Y (fun i => Z (π i))) ≤ B) :
    (∫⁻ d, ENNReal.ofReal (‖G.piece d‖ ^ 2) ∂rawSlab G s (Y,Z)) ≤
      permutationBound N B := by
  rw [rawSlab, lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure, tsum_fintype]
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum
  intro π _
  have hp : Measurable (fun x : SlabPath N X => ((⟨π,π.bijective⟩ : PermCode N),x)) :=
    measurable_const.prodMk measurable_id
  rw [lintegral_map (hpiece.norm.pow_const 2).ennreal_ofReal
    hp]
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hB π)

lemma norm_sum_sq_le {ι : Type*} [Fintype ι] (v : ι → R3) :
    ‖∑ i, v i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
    (norm_sum_le _ _)).trans (by simpa using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖v i‖)))

lemma lintegral_norm_sum_sq_bound {A ι : Type*} [MeasurableSpace A] [Fintype ι]
    (μ : Measure A) (f : ι → A → R3) (hf : ∀ i, Measurable (f i)) (B : ℝ≥0∞)
    (hB : ∀ i, (∫⁻ x, ENNReal.ofReal (‖f i x‖ ^ 2) ∂μ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (‖∑ i, f i x‖ ^ 2) ∂μ) ≤
      (Fintype.card ι : ℝ≥0∞) ^ 2 * B := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((Fintype.card ι : ℝ) * ∑ i, ‖f i x‖ ^ 2) ∂μ :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (norm_sum_sq_le _)
    _ = (Fintype.card ι : ℝ≥0∞) * ∑ i, ∫⁻ x, ENNReal.ofReal (‖f i x‖ ^ 2) ∂μ := by
      simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun i _ =>
        (hf i).norm.pow_const 2 |>.ennreal_ofReal)), lintegral_finsetSum]
      · simp
      · intro i _
        exact ((hf i).norm.pow_const 2).ennreal_ofReal
    _ ≤ _ := by
      calc
        _ ≤ (Fintype.card ι : ℝ≥0∞) * ∑ _i : ι, B :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hB i)
        _ = _ := by simp [pow_two, mul_assoc]

end SFLean.Full.W.SLW037
