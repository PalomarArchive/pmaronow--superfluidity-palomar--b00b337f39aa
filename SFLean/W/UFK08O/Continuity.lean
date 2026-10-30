module

public import SFLean.W.UFK08O.ZeroLimit
public import SFLean.W.UFK07S.KernelAction
public import SFLean.W.UFK10S.PeriodicZeroGrowth
public import OAI.Analysis.HardSphere.Comparison.LaplaceIntegrand

@[expose] public section

/-! Clamped strong continuity of the represented periodic zero-potential family.

The small-time limit of the Gaussian-endpoint representation gives weak convergence on the
scalar components of compact smooth jets.  Contraction (`UFK10S`) upgrades this to strong
convergence, and a closed-submodule argument extends it to the whole closed scalar carrier.
The proved composition law (`UFK07S`) then gives clamped continuity at every time. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK08O

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.Operators
open SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

/-- Weak limit at zero on the scalar component of a continuous supported vector. -/
theorem inner_tendsto (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (P : ℝ → Space ι L G →L[ℂ] Space ι L G)
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P)
    (f : Periodic ι L → ℂ) (hf : Continuous f) (hfG : ∀ x, x ∉ G → f x = 0)
    (hm : MemLp f 2 (periodicLaw ι L)) (hmem : hm.toLp f ∈ Space ι L G) :
    Tendsto (fun t : ℝ => inner ℂ (⟨hm.toLp f, hmem⟩ : Space ι L G)
      (P t ⟨hm.toLp f, hmem⟩)) (𝓝[>] 0)
      (𝓝 (inner ℂ (⟨hm.toLp f, hmem⟩ : Space ι L G) ⟨hm.toLp f, hmem⟩)) := by
  letI := HFKA06.periodicLaw_finite ι L
  set g : Space ι L G := ⟨hm.toLp f, hmem⟩ with hgdef
  have hself : inner ℂ g g = ∫ x, star (f x) * f x ∂periodicLaw ι L := by
    change inner ℂ (hm.toLp f) (hm.toLp f) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  have h1 : (fun p : Periodic ι L × Periodic ι L => (hm.toLp f : PeriodicL2 ι L) p.1) =ᵐ[
      (periodicLaw ι L).prod (periodicLaw ι L)] fun p => f p.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hm.coeFn_toLp
  have h2 : (fun p : Periodic ι L × Periodic ι L => (hm.toLp f : PeriodicL2 ι L) p.2) =ᵐ[
      (periodicLaw ι L).prod (periodicLaw ι L)] fun p => f p.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hm.coeFn_toLp
  have hpos (t : ℝ) (ht : 0 < t) :
      inner ℂ g (P t g) = ∫ ω, sampleIntegrand κ G f t ω ∂sampleLaw ι L := by
    rw [(hpair t ht g g).2]
    have hΦ : Measurable (fun p : Periodic ι L × Periodic ι L => star (f p.1) * f p.2) :=
      (hf.star.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)
    calc ∫ z, kernelPair (periodicLaw ι L)
          (periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩) g g z
          ∂((periodicLaw ι L).prod (periodicLaw ι L))
        = ∫ p, periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩ p.1 p.2 *
            (star (f p.1) * f p.2) ∂((periodicLaw ι L).prod (periodicLaw ι L)) := by
          apply integral_congr_ae
          filter_upwards [h1, h2] with p hp1 hp2
          change star ((hm.toLp f : PeriodicL2 ι L) p.1) *
              periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩ p.1 p.2 *
                (hm.toLp f : PeriodicL2 ι L) p.2 = _
          rw [hp1, hp2]
          ring
      _ = _ := integral_kernel_eq κ hκ G hG ⟨t, ht⟩ _ hΦ
  rw [hself]
  apply ((sample_tendsto κ G hG f hf hfG).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hpos t ht).symm

/-- Strong limit at zero on the scalar component of a continuous supported vector. -/
theorem generator_tendsto (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (P : ℝ → Space ι L G →L[ℂ] Space ι L G)
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P)
    (hnorm : ∀ t, 0 ≤ t → ∀ v, ‖P t v‖ ≤ ‖v‖)
    (f : Periodic ι L → ℂ) (hf : Continuous f) (hfG : ∀ x, x ∉ G → f x = 0)
    (hm : MemLp f 2 (periodicLaw ι L)) (hmem : hm.toLp f ∈ Space ι L G) :
    Tendsto (fun t : ℝ => P t ⟨hm.toLp f, hmem⟩) (𝓝[>] 0) (𝓝 ⟨hm.toLp f, hmem⟩) := by
  set g : Space ι L G := ⟨hm.toLp f, hmem⟩ with hgdef
  have hin := inner_tendsto κ hκ G hG P hpair f hf hfG hm hmem
  have hre : Tendsto (fun t : ℝ => 2 * (‖g‖ ^ 2 - (inner ℂ g (P t g)).re)) (𝓝[>] 0)
      (𝓝 0) := by
    have hr := (Complex.continuous_re.tendsto _).comp hin
    have hgg : (inner ℂ g g).re = ‖g‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hgg] at hr
    have := (tendsto_const_nhds (x := ‖g‖ ^ 2)).sub hr
    simpa using this.const_mul 2
  have hsq : Tendsto (fun t : ℝ => ‖P t g - g‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun t => by positivity) _ hre
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hle := hnorm t (le_of_lt ht) g
    rw [@norm_sub_sq ℂ, inner_re_symm]
    have hre' : (inner ℂ g (P t g)).re = RCLike.re (inner ℂ g (P t g)) := rfl
    rw [← hre']
    nlinarith [norm_nonneg (P t g), norm_nonneg g]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this

end SFLean.Full.W.UFK08O
