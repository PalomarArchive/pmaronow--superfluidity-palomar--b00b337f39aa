module

public import SFLean.W.THW005.MinmaxUpper
public import SFLean.W.THW023.StateLaw
public import SFLean.W.THW024.StateEntropy

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THX005

open SFLean.Full.Thermal.Energy

theorem potential_nonneg {g : Geometry} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) (u : Jet g j) : 0 ≤ potential W u := by
  exact integral_nonneg fun X => mul_nonneg
    (THW005.particleSum_bounds hW.2.choose_spec.2 X).1 (sq_nonneg _)

theorem potential_le {g : Geometry} {j : ℕ} {W : Point → ℝ} {M : ℝ}
    (hW : boundedField W) (hM : ∀ x, 0 ≤ W x ∧ W x ≤ M) (u : Jet g j) :
    potential W u ≤ (j : ℝ) * M * ‖u.1‖ ^ 2 := by
  have hi : Integrable (fun X => ‖u.1 X‖ ^ 2) (configLaw g j) :=
    (Lp.memLp u.1).integrable_norm_pow (by norm_num)
  calc
    potential W u ≤ ∫ X, ((j : ℝ) * M) * ‖u.1 X‖ ^ 2 ∂configLaw g j :=
      integral_mono_ae (THW005.potential_integrable hW u) (hi.const_mul _)
        (ae_of_all _ fun X => mul_le_mul_of_nonneg_right
          (THW005.particleSum_bounds hM X).2 (sq_nonneg _))
    _ = (j : ℝ) * M * ‖u.1‖ ^ 2 := by
      rw [integral_const_mul, THW023.scalar_norm_sq_integral]

theorem fieldEnergy_lower {g : Geometry} {j : ℕ} {W : Point → ℝ} {M : ℝ}
    (hW : boundedField W) (hM : ∀ x, 0 ≤ W x ∧ W x ≤ M) (u : Jet g j) :
    -((j : ℝ) * M) * ‖u.1‖ ^ 2 ≤ fieldEnergy W u := by
  have hp := potential_le hW hM u
  have hk := kinetic_nonneg u
  dsimp only [fieldEnergy]
  linarith

theorem state_potential_hasSum {g : Geometry} {r : ℝ} {j : ℕ}
    {σ : State g j} (hσ : stateValid r univ σ) {W : Point → ℝ}
    (hW : boundedField W) :
    HasSum (fun k => σ.weight k * potential W (σ.vector k))
      (expect σ (particleSum W)) := by
  obtain ⟨M, hM, hWM⟩ := hW.2
  have hb (X : Config j) : |particleSum W X| ≤ (j : ℝ) * M := by
    rw [abs_of_nonneg (THW005.particleSum_bounds hWM X).1]
    exact (THW005.particleSum_bounds hWM X).2
  have he := (THW023.StateLawStatement_holds g r j univ σ hσ).2
    (particleSum W) (THW005.particleSum_measurable hW.1) ⟨_, hb⟩
  have hs : Summable (fun k => σ.weight k * potential W (σ.vector k)) := by
    apply Summable.of_nonneg_of_le
      (fun k => mul_nonneg (hσ.1 k) (potential_nonneg hW _)) _
      (hσ.2.1.summable.mul_right ((j : ℝ) * M))
    intro k
    by_cases hk : 0 < σ.weight k
    · have hp := potential_le hW hWM (σ.vector k)
      rw [(hσ.2.2.1 k hk).2, one_pow, mul_one] at hp
      exact mul_le_mul_of_nonneg_left hp (hσ.1 k)
    · have hz := le_antisymm (le_of_not_gt hk) (hσ.1 k)
      simp [hz]
  exact he.2.symm ▸ hs.hasSum

theorem state_fieldEnergy_hasSum {g : Geometry} {r : ℝ} {j : ℕ}
    {σ : State g j} (hσ : stateValid r univ σ) (hK : finiteKinetic σ)
    {W : Point → ℝ} (hW : boundedField W) :
    HasSum (fun k => σ.weight k * fieldEnergy W (σ.vector k))
      (stateKinetic σ - expect σ (particleSum W)) := by
  simpa only [fieldEnergy, stateKinetic, mul_sub] using
    hK.hasSum.sub (state_potential_hasSum hσ hW)

theorem formPair_conj {g : Geometry} {j : ℕ} (W : Point → ℝ) (u v : Jet g j) :
    star (formPair W u v) = formPair W v u := by
  unfold formPair
  simp only [RCLike.star_def, map_sub, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun p _ => inner_conj_symm _ _
  · rw [← integral_conj]
    congr 1
    funext X
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    ring

theorem formPair_sub_right {g : Geometry} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) (v u w : Jet g j) :
    formPair W v (u - w) = formPair W v u - formPair W v w := by
  simpa only [sub_eq_add_neg, neg_one_smul, neg_mul, one_mul] using
    (THW005.formPair_add_right hW v u (-w)).trans
      (by rw [show -w = (-1 : ℂ) • w by simp, THW005.formPair_smul_right]; ring)

theorem formPair_sub_left {g : Geometry} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) (v u w : Jet g j) :
    formPair W (u - w) v = formPair W u v - formPair W w v := by
  rw [← formPair_conj, formPair_sub_right hW]
  simp only [star_sub, formPair_conj]

theorem eigenvalue_eq_fieldEnergy {g : Geometry} {r : ℝ} {j : ℕ}
    {W : Point → ℝ} {a : ℝ} {u : Jet g j}
    (hu : weakEigenvector g r j W a u) (hn : ‖u.1‖ = 1) :
    a = fieldEnergy W u := by
  have h := hu.2 u hu.1
  rw [THW005.formPair_self, inner_self_eq_norm_sq_to_K, hn] at h
  apply Complex.ofReal_injective
  simpa using h.symm

theorem finite_spectral_form_bound {ι : Type*} [Fintype ι]
    {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ} {M : ℝ}
    (hW : boundedField W) (hM : ∀ x, 0 ≤ W x ∧ W x ≤ M)
    {v : ι → Jet g j} {a : ι → ℝ}
    (hv : Orthonormal ℂ (fun i => (v i).1))
    (he : ∀ i, weakEigenvector g r j W (a i) (v i))
    (u : Jet g j) (hu : u ∈ formDomain g r j univ true) :
    (∑ i, (a i + (j : ℝ) * M) * ‖inner ℂ (v i).1 u.1‖ ^ 2) ≤
      fieldEnergy W u + (j : ℝ) * M * ‖u.1‖ ^ 2 := by
  let c : ι → ℂ := fun i => inner ℂ (v i).1 u.1
  let w : Jet g j := ∑ i, c i • v i
  have hc (i : ι) : c i * inner ℂ u.1 (v i).1 = (‖c i‖ ^ 2 : ℝ) := by
    calc
      _ = c i * starRingEnd ℂ (c i) := congrArg (c i * ·) (inner_conj_symm _ _).symm
      _ = _ := by simpa using (RCLike.mul_conj (c i))
  have hwinner : inner ℂ u.1 w.1 = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [w]
    rw [THW005.scalar_sum, inner_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by
      rw [inner_smul_right, hc, Complex.ofReal_pow]
  have hucross : formPair W u w = ((∑ i, a i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [w]
    rw [THW005.formPair_sum_right hW]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [THW005.formPair_smul_right, (he i).2 u hu, mul_left_comm, hc,
      Complex.ofReal_pow]
  have hww : formPair W w w = ((∑ i, a i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [THW005.formPair_self]
    exact congrArg Complex.ofReal (THW005.finite_eigen_sum_energy hW hv he c)
  have hres : fieldEnergy W (u-w) = fieldEnergy W u - ∑ i, a i * ‖c i‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    rw [← THW005.formPair_self, formPair_sub_left hW, formPair_sub_right hW,
      formPair_sub_right hW, THW005.formPair_self, hucross, hww,
      ← formPair_conj W u w, hucross]
    simp only [RCLike.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hn : ‖(u-w).1‖ ^ 2 = ‖u.1‖ ^ 2 - ∑ i, ‖c i‖ ^ 2 := by
    change ‖u.1 - w.1‖ ^ 2 = _
    rw [norm_sub_sq (𝕜 := ℂ), hwinner]
    have hw := THW005.orthonormal_scalar_sum_norm_sq hv c
    change ‖w.1‖ ^ 2 = _ at hw
    rw [hw]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hbound := fieldEnergy_lower hW hM (u-w)
  rw [hres, hn] at hbound
  change (∑ i, (a i + (j : ℝ) * M) * ‖c i‖ ^ 2) ≤ _
  simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

theorem weakEigenvalue_lower {ι : Type*}
    {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ} {M : ℝ}
    (hW : boundedField W) (hM : ∀ x, 0 ≤ W x ∧ W x ≤ M)
    {v : ι → Jet g j} {a : ι → ℝ}
    (hv : Orthonormal ℂ (fun i => (v i).1))
    (he : ∀ i, weakEigenvector g r j W (a i) (v i)) (i : ι) :
    -((j : ℝ) * M) ≤ a i := by
  have h := fieldEnergy_lower hW hM (v i)
  rw [hv.norm_eq_one, one_pow, mul_one, ← eigenvalue_eq_fieldEnergy (he i)
    (hv.norm_eq_one i)] at h
  exact h

theorem spectral_form_bound {ι : Type*}
    {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ} {M : ℝ}
    (hW : boundedField W) (hM : ∀ x, 0 ≤ W x ∧ W x ≤ M)
    {v : ι → Jet g j} {a : ι → ℝ}
    (hv : Orthonormal ℂ (fun i => (v i).1))
    (he : ∀ i, weakEigenvector g r j W (a i) (v i))
    (u : Jet g j) (hu : u ∈ formDomain g r j univ true) :
    Summable (fun i => (a i + (j : ℝ) * M) * ‖inner ℂ (v i).1 u.1‖ ^ 2) ∧
    (∑' i, (a i + (j : ℝ) * M) * ‖inner ℂ (v i).1 u.1‖ ^ 2) ≤
      fieldEnergy W u + (j : ℝ) * M * ‖u.1‖ ^ 2 := by
  have hp (i : ι) : 0 ≤ (a i + (j : ℝ) * M) * ‖inner ℂ (v i).1 u.1‖ ^ 2 :=
    mul_nonneg (by linarith [weakEigenvalue_lower hW hM hv he i]) (sq_nonneg _)
  have hfinite (s : Finset ι) :
      (∑ i ∈ s, (a i + (j : ℝ) * M) * ‖inner ℂ (v i).1 u.1‖ ^ 2) ≤
        fieldEnergy W u + (j : ℝ) * M * ‖u.1‖ ^ 2 := by
    have h := finite_spectral_form_bound hW hM
      (hv.comp (fun i : s => i.val) Subtype.val_injective) (fun i : s => he i.val) u hu
    rw [← Finset.sum_attach s (fun i => (a i + (j : ℝ) * M) * ‖inner ℂ (v i).1 u.1‖ ^ 2)]
    exact h
  exact ⟨summable_of_sum_le hp hfinite, Real.tsum_le_of_sum_le hp hfinite⟩

theorem temperature_pos_of_heat {a : ℕ → ℝ} {T m : ℝ}
    (hm : ∀ k, m ≤ a k) (hs : Summable (fun k => Real.exp (-a k / T))) :
    0 < T := by
  by_contra h
  have hT : T ≤ 0 := le_of_not_gt h
  have hcoef : 0 ≤ -(T⁻¹) := neg_nonneg.mpr (inv_nonpos.mpr hT)
  have hle (k : ℕ) : Real.exp (-m / T) ≤ Real.exp (-a k / T) := by
    apply Real.exp_le_exp.mpr
    convert mul_le_mul_of_nonneg_left (hm k) hcoef using 1 <;> ring
  have hc : Summable (fun _ : ℕ => Real.exp (-m / T)) :=
    Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hle hs
  exact (Real.exp_ne_zero _) (tendsto_nhds_unique tendsto_const_nhds hc.tendsto_atTop_zero)

end SFLean.Full.W.THX005
