module

public import SFLean.W.HFKA05.SmallTime

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA05

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05

section Evolution

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem pairing_tendsto_zero {P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP : HeatEvolutionStatement P M) (g : H) :
    Tendsto (fun t : ℝ => (inner ℂ g (P t g)).re) (𝓝[>] 0) (𝓝 (‖g‖^2)) := by
  rcases hP with ⟨hid, _, hc, _, _⟩
  have hcont : Continuous (fun t : ℝ => (inner ℂ g (P (max 0 t) g)).re) := by
    exact Complex.continuous_re.comp (continuous_const.inner (hc g))
  have hself : (inner ℂ g g).re = ‖g‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) g).symm
  have hlim : Tendsto (fun t : ℝ => (inner ℂ g (P (max 0 t) g)).re)
      (𝓝[>] 0) (𝓝 (‖g‖^2)) := by
    simpa only [max_self, hid, one_apply_eq_self, hself] using
      hcont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [max_eq_right (show 0 ≤ t from le_of_lt ht)]

theorem shifted_pair_abs_le {P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP : HeatEvolutionStatement P M) (g : H) (t : ℝ) (ht : 0 ≤ t) :
    |Real.exp (-M*t) * (inner ℂ g (P t g)).re| ≤ ‖g‖^2 := by
  have hb : |(inner ℂ g (P t g)).re| ≤ ‖g‖ * (Real.exp (M*t) * ‖g‖) :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hP.2.2.2.2 t ht g) (norm_nonneg g)))
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-M*t) * |(inner ℂ g (P t g)).re| ≤
        Real.exp (-M*t) * (‖g‖ * (Real.exp (M*t) * ‖g‖)) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
    _ = (Real.exp (-M*t) * Real.exp (M*t)) * ‖g‖^2 := by ring
    _ = ‖g‖^2 := by rw [← Real.exp_add]; simp

/-- No compactness of the spatial domain is used. Strong continuity and the
exponential growth bounds control times away from zero. -/
theorem shifted_pairing_linear_error {P₀ P : ℝ → H →L[ℂ] H} {M v : ℝ}
    (hP₀ : HeatEvolutionStatement P₀ 0) (hP : HeatEvolutionStatement P M) (g : H)
    (hv : Tendsto (fun t : ℝ => t⁻¹ *
      ((inner ℂ g (P₀ t g)).re - (inner ℂ g (P t g)).re)) (𝓝[>] 0) (𝓝 v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      |(inner ℂ g (P₀ t g)).re -
        Real.exp (-M*t) * (inner ℂ g (P t g)).re| ≤ C*t := by
  have hl := shifted_difference_tendsto _ _ M v (‖g‖^2) hv (pairing_tendsto_zero hP g)
  apply linear_bound_of_quotient_tendsto _ _ (2*‖g‖^2) (by positivity) hl
  intro t ht _
  have ha : |(inner ℂ g (P₀ t g)).re| ≤ ‖g‖^2 := by
    simpa using shifted_pair_abs_le hP₀ g t ht.le
  have hb := shifted_pair_abs_le hP g t ht.le
  exact (abs_sub _ _).trans (by linarith)

end Evolution

section Kernel

variable {X : Type} [MeasurableSpace X] {ι : Type}
    (μ : Measure X) (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))
    (q₀ : Operators.FormJet (Lp ℂ 2 μ) ι → ℝ)
    (K₀ K : Defs.Paths.Duration → X → X → ℂ)

/-- The entire form-domain criterion and the exact unshifted energy limit
transfer from a scalar first variation on every carrier vector. -/
theorem kernelEnergy_of_firstVariation (M : ℝ) (v : Lp ℂ 2 μ → ℝ)
    (hzero : KernelEnergyStatement μ D q₀ K₀ 0)
    (P : ℝ → Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D)
    (hpair : KernelPairingStatement μ D K P) (hP : HeatEvolutionStatement P M)
    (hv : ∀ P₀ : ℝ → Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D,
      KernelPairingStatement μ D K₀ P₀ → HeatEvolutionStatement P₀ 0 →
      ∀ g : Operators.physicalSpace D,
        Tendsto (fun t : ℝ => t⁻¹ *
          ((inner ℂ g (P₀ t g)).re - (inner ℂ g (P t g)).re))
          (𝓝[>] 0) (𝓝 (v g))) :
    KernelEnergyStatement μ D (fun u => q₀ u + v (Operators.scalar u)) K M := by
  rcases hzero with ⟨P₀, hpair₀, hid₀, hsg₀, hc₀, hsa₀, hb₀, he₀, hd₀⟩
  have hP₀ : HeatEvolutionStatement P₀ 0 := ⟨hid₀, hsg₀, hc₀, hsa₀, hb₀⟩
  rcases hP with ⟨hid, hsg, hc, hsa, hb⟩
  refine ⟨P, hpair, hid, hsg, hc, hsa, hb, ?_, ?_⟩
  · intro g
    have hv' := hv P₀ hpair₀ hP₀ g
    obtain ⟨C, hC, herror⟩ := shifted_pairing_linear_error hP₀
      ⟨hid, hsg, hc, hsa, hb⟩ g hv'
    have hiff := energy_bound_iff_of_linear_error
      (fun t => (inner ℂ g (P₀ t g)).re)
      (fun t => Real.exp (-M*t) * (inner ℂ g (P t g)).re) (‖g‖^2) C hC herror
    have hz := he₀ g
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hz
    exact hiff.symm.trans hz
  · intro u hu g hus
    have h₀ := hd₀ u hu g hus
    have h₁ := hv P₀ hpair₀ hP₀ g
    rw [← hus] at h₁
    convert h₀.add h₁ using 1
    ext t
    ring

end Kernel

end SFLean.Full.W.HFKA05
