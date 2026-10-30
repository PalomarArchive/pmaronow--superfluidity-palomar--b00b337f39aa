module

public import SFLean.W.AMM36.Occupations

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal Topology
open Filter
namespace SFLean.Full.W.AMM36

theorem tsum_fin_product (L : ℕ) (g : Fin L → ℕ → ℝ≥0∞) :
    (∑' o : Fin L → ℕ, ∏ m, g m (o m)) = ∏ m, ∑' r, g m r := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (L + 1) => ℕ)).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ih, ENNReal.tsum_mul_right]

theorem tsum_occupationFactor (x : ℕ → ℝ) (hx : ∀ m, 0 ≤ x m) (m : ℕ) :
    (∑' r, occupationFactor x m r) = ENNReal.ofReal (Real.exp (x m)) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp (x m)
  have he : (∑' r : ℕ, (x m) ^ r / (r.factorial : ℝ)) = Real.exp (x m) := by
    simpa only [Real.exp_eq_exp_ℝ] using hs.tsum_eq
  rw [← he, ENNReal.ofReal_tsum_of_nonneg
    (fun r => div_nonneg (pow_nonneg (hx m) r) (by positivity)) hs.summable]
  apply tsum_congr
  intro r
  simp [occupationFactor, ENNReal.ofReal_div_of_pos, Nat.factorial_pos,
    ENNReal.ofReal_pow, hx m]

theorem finite_occupation_mass (x : ℕ → ℝ) (hx : ∀ m, 0 ≤ x m) (L : ℕ) :
    (∑' o : Fin L → ℕ, occupationMass x (extendOccupation L o)) =
      ENNReal.ofReal (Real.exp (∑ m : Fin L, x m)) := by
  simp_rw [occupationMass_extend]
  rw [tsum_fin_product]
  simp_rw [tsum_occupationFactor x hx]
  rw [Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun (m : Fin L) _ => Real.exp_nonneg (x m))]

theorem occupationMass_tsum (x : ℕ → ℝ) (hx : ∀ m, 0 ≤ x m) (hs : Summable x) :
    (∑' f : ℕ →₀ ℕ, occupationMass x f) =
      ENNReal.ofReal (Real.exp (∑' m, x m)) := by
  classical
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    obtain ⟨L, hL⟩ := (s.biUnion Finsupp.support).exists_nat_subset_range
    have hsupport (f : ℕ →₀ ℕ) (hf : f ∈ s) : f.support ⊆ Finset.range L :=
      (Finset.subset_biUnion_of_mem Finsupp.support hf).trans hL
    let restrict : (ℕ →₀ ℕ) → (Fin L → ℕ) := fun f m => f m
    have hinj : Set.InjOn restrict (s : Set (ℕ →₀ ℕ)) := by
      intro f hf g hg hfg
      calc
        f = extendOccupation L (restrict f) :=
          (extendOccupation_restrict f L (hsupport f hf)).symm
        _ = extendOccupation L (restrict g) := congrArg (extendOccupation L) hfg
        _ = g := extendOccupation_restrict g L (hsupport g hg)
    calc
      ∑ f ∈ s, occupationMass x f =
          ∑ o ∈ s.image restrict, occupationMass x (extendOccupation L o) := by
        rw [Finset.sum_image hinj]
        apply Finset.sum_congr rfl
        intro f hf
        rw [extendOccupation_restrict f L (hsupport f hf)]
      _ ≤ ∑' o : Fin L → ℕ, occupationMass x (extendOccupation L o) :=
        ENNReal.sum_le_tsum _
      _ = ENNReal.ofReal (Real.exp (∑ m : Fin L, x m)) := finite_occupation_mass x hx L
      _ ≤ ENNReal.ofReal (Real.exp (∑' m, x m)) := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        rw [Fin.sum_univ_eq_sum_range]
        exact hs.sum_le_tsum (Finset.range L) (fun m _ => hx m)
  · have hlim : Tendsto (fun L : ℕ =>
        ENNReal.ofReal (Real.exp (∑ m : Fin L, x m))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∑' m, x m)))) := by
      simp_rw [Fin.sum_univ_eq_sum_range]
      exact ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp
        hs.hasSum.tendsto_sum_nat)
    apply le_of_tendsto hlim
    apply Filter.Eventually.of_forall
    intro L
    rw [← finite_occupation_mass x hx L]
    exact ENNReal.tsum_comp_le_tsum_of_injective (extendOccupation_injective L)
      (occupationMass x)

end SFLean.Full.W.AMM36
