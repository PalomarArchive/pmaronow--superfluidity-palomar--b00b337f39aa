module

public import SFLean.W.UFK27O.Comparison
public import SFLean.W.UFK27O.Localize
public import SFLean.W.UFK27O.TimeMeasurability
public import SFLean.W.UFK27S.CoreLifting
public import SFLean.W.UFK07S.Close
public import SFLean.W.UFK10S.PeriodicZeroGrowth

@[expose] public section

/-! The Laplace vector of a killed evolution on an inner domain lies in the weighted core
of the outer domain, with a uniform graph bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK27O

open Operators Contrib.BHYP Contrib.HFKA OAI.HardSphere

section Abstract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem laplace_shift_of_integrable (K : ℝ → E →L[ℂ] E)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → K (s+t) = (K s).comp (K t)) (f : E)
    (hi : ∀ a : ℝ, 0 ≤ a → IntegrableOn (laplaceIntegrand K f) (Ioi a))
    {h : ℝ} (hh : 0 ≤ h) :
    K h (semigroupLaplace K f) = Real.exp h •
      (semigroupLaplace K f - ∫ s in (0:ℝ)..h, laplaceIntegrand K f s) := by
  have hi0 := hi 0 le_rfl
  have he : K h (semigroupLaplace K f) =
      Real.exp h • ∫ s in Ioi (0:ℝ), laplaceIntegrand K f (s+h) := by
    rw [semigroupLaplace, ← (K h).integral_comp_comm hi0, ← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hsh : 0 ≤ s+h := add_nonneg hs0 hh
    dsimp only [laplaceIntegrand]
    rw [max_eq_right hs0, max_eq_right hsh, (K h).map_smul_of_tower,
      show s+h = h+s from add_comm s h, hadd h s hh hs0, ContinuousLinearMap.comp_apply,
      smul_smul]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, integral_Ioi_add, zero_add]
  congr 1
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi0 (hi h hh)
  exact eq_sub_of_add_eq' hsplit

theorem laplace_norm_sub_le_of_integrable (K : ℝ → E →L[ℂ] E)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → K (s+t) = (K s).comp (K t))
    (hnorm : ∀ t, 0 ≤ t → ∀ f, ‖K t f‖ ≤ ‖f‖) (f : E)
    (hi : ∀ a : ℝ, 0 ≤ a → IntegrableOn (laplaceIntegrand K f) (Ioi a))
    {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    ‖semigroupLaplace K f - K h (semigroupLaplace K f)‖ ≤ (2 * Real.exp 1) * h * ‖f‖ := by
  have hexp : Real.exp h - 1 ≤ Real.exp 1 * h := by
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-h)) (Real.exp_nonneg h)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    have hm2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh1) hh
    nlinarith
  have he1 : 1 ≤ Real.exp h := by simpa using Real.exp_le_exp.mpr hh
  have hint : ‖∫ s in (0:ℝ)..h, laplaceIntegrand K f s‖ ≤ h * ‖f‖ := by
    have hb : ∀ s ∈ Set.uIoc (0:ℝ) h, ‖laplaceIntegrand K f s‖ ≤ ‖f‖ := by
      intro s hs
      rw [Set.uIoc_of_le hh] at hs
      dsimp only [laplaceIntegrand]
      rw [max_eq_right (le_of_lt hs.1), norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (-s) * ‖f‖ := mul_le_mul_of_nonneg_left
          (hnorm s (le_of_lt hs.1) f) (Real.exp_nonneg _)
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (by
          simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr (le_of_lt hs.1))) (norm_nonneg _)
        _ = ‖f‖ := one_mul _
    simpa only [sub_zero, abs_of_nonneg hh, mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [laplace_shift_of_integrable K hadd f hi hh]
  have heq : semigroupLaplace K f - Real.exp h •
      (semigroupLaplace K f - ∫ s in (0:ℝ)..h, laplaceIntegrand K f s) =
      (1 - Real.exp h) • semigroupLaplace K f +
        Real.exp h • ∫ s in (0:ℝ)..h, laplaceIntegrand K f s := by module
  rw [heq]
  calc
    _ ≤ ‖(1 - Real.exp h) • semigroupLaplace K f‖ +
      ‖Real.exp h • ∫ s in (0:ℝ)..h, laplaceIntegrand K f s‖ := norm_add_le _ _
    _ = (Real.exp h - 1) * ‖semigroupLaplace K f‖ +
      Real.exp h * ‖∫ s in (0:ℝ)..h, laplaceIntegrand K f s‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos (by linarith), abs_of_pos (Real.exp_pos _)]
      ring
    _ ≤ (Real.exp 1 * h) * ‖f‖ + Real.exp 1 * (h * ‖f‖) := by
      apply add_le_add
      · exact mul_le_mul hexp (W.UFK27S.laplace_norm_le_of_contraction K hnorm f (hi 0 le_rfl))
          (norm_nonneg _) (by positivity)
      · exact mul_le_mul (Real.exp_le_exp.mpr hh1) hint (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by ring

end Abstract

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

/-- The inner Laplace vector has a whole-torus core jet localized in the outer domain. -/
theorem inner_laplace_core (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    {G H : Set (Periodic ι L)} (hG : IsOpen G) (hH : IsOpen H) (hHG : closure H ⊆ G)
    (Q : ℝ → physicalSpace (periodicFormDomain ι L H) →L[ℂ]
      physicalSpace (periodicFormDomain ι L H))
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L H) (periodicKernel ι L κ H (fun _ => 0)) Q)
    (hz : ∀ t, t ≤ 0 → Q t = 1) (f : physicalSpace (periodicFormDomain ι L H)) :
    ∃ u ∈ periodicFormDomain ι L G,
      scalar u = (semigroupLaplace (E := physicalSpace (periodicFormDomain ι L H)) Q f :
        PeriodicL2 ι L) ∧
      ∑ i, κ i * ‖gradient u i‖ ^ 2 ≤ 4 * Real.exp 1 * ‖f‖ ^ 2 := by
  letI : CompleteSpace (physicalSpace (periodicFormDomain ι L H)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hadd := W.UFK07S.PeriodicZeroCompositionStatement_holds ι L κ hκ H hH Q hpair hz
  have hnorm : ∀ t, 0 ≤ t → ∀ g, ‖Q t g‖ ≤ ‖g‖ := by
    intro t ht g
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      W.UFK10S.PeriodicZeroGrowthStatement_holds ι L κ hκ H hH Q hpair hz t ht g
  have hi : ∀ a : ℝ, 0 ≤ a → IntegrableOn (laplaceIntegrand Q f) (Ioi a) :=
    fun a ha => laplace_integrable κ hκ H hH Q hpair hnorm f ha
  set R := semigroupLaplace Q f with hR
  have hRf : ‖R‖ ≤ ‖f‖ := W.UFK27S.laplace_norm_le_of_contraction Q hnorm f (hi 0 le_rfl)
  have hfree (n : ℕ) : ‖(R : PeriodicL2 ι L)‖ ^ 2 - (inner ℂ (R : PeriodicL2 ι L)
      (freeVec ι L κ hκ ⟨bufferTime n, W.HFKA.bufferTime_pos n⟩ (R : PeriodicL2 ι L))).re ≤
        (4 * Real.exp 1 * ‖f‖ ^ 2) * bufferTime n := by
    have hs := W.HFKA.bufferTime_pos n
    have hs1 : bufferTime n ≤ 1 := by
      unfold bufferTime
      apply inv_le_one_of_one_le₀
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcmp := free_le_twice_killed κ hκ H hH ⟨bufferTime n, hs⟩ (R : PeriodicL2 ι L)
    have hp := (hpair (bufferTime n) hs R R).2
    have hinner : inner ℂ (R : PeriodicL2 ι L) ((Q (bufferTime n) R : _) : PeriodicL2 ι L) =
        inner ℂ R (Q (bufferTime n) R) := rfl
    rw [← hp, ← hinner] at hcmp
    have hdef : ‖R‖ ^ 2 - (inner ℂ R (Q (bufferTime n) R)).re ≤
        ‖R‖ * ‖R - Q (bufferTime n) R‖ := by
      have h := re_inner_le_norm (𝕜 := ℂ) R (R - Q (bufferTime n) R)
      simp only [inner_sub_right, map_sub, RCLike.re_to_complex] at h
      have he : (inner ℂ R R).re = ‖R‖ ^ 2 := by
        simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) R)
      rw [he] at h
      exact h
    have hsub := laplace_norm_sub_le_of_integrable Q hadd hnorm f hi hs.le hs1
    have hmul := mul_le_mul hRf hsub (norm_nonneg _) (norm_nonneg _)
    have hnR : ‖(R : PeriodicL2 ι L)‖ = ‖R‖ := rfl
    rw [hnR] at hcmp ⊢
    change ‖R‖ ^ 2 - (inner ℂ R (Q (bufferTime n) R)).re ≤ _ at hdef
    have hRe : (inner ℂ (R : PeriodicL2 ι L) ((Q (bufferTime n) R : _) : PeriodicL2 ι L)).re =
        (inner ℂ R (Q (bufferTime n) R)).re := rfl
    rw [hRe] at hcmp
    nlinarith [norm_nonneg f]
  obtain ⟨u, hu, hus, hue⟩ := free_graph κ hκ (R : PeriodicL2 ι L) _ hfree
  refine ⟨u, ?_, hus, hue⟩
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hu' : u ∈ periodicFormDomain ι L univ := hu
  apply core_of_compact_support hG isClosed_closure.isCompact hHG hu'
  rw [hus]
  filter_upwards [W.UFK27S.periodic_space_supported hH R] with x hx
  exact fun hn => hx (fun hh => hn (subset_closure hh))

/-- The same Laplace vector in the actual weighted core, with a graph bound. -/
theorem inner_laplace_weighted (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    {G H : Set (Periodic ι L)} (hG : IsOpen G) (hH : IsOpen H) (hHG : closure H ⊆ G)
    (Q : ℝ → physicalSpace (periodicFormDomain ι L H) →L[ℂ]
      physicalSpace (periodicFormDomain ι L H))
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L H) (periodicKernel ι L κ H (fun _ => 0)) Q)
    (hz : ∀ t, t ≤ 0 → Q t = 1) (f : physicalSpace (periodicFormDomain ι L H)) :
    ∃ v ∈ W.HFKA06.weightedCore ι L κ G,
      scalar v = (semigroupLaplace (E := physicalSpace (periodicFormDomain ι L H)) Q f :
        PeriodicL2 ι L) ∧
      ‖v‖ ^ 2 ≤ (1 + 4 * Real.exp 1) * ‖f‖ ^ 2 := by
  letI : CompleteSpace (physicalSpace (periodicFormDomain ι L H)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨u, hu, hus, hue⟩ := inner_laplace_core κ hκ hG hH hHG Q hpair hz f
  have hnorm : ∀ t, 0 ≤ t → ∀ g, ‖Q t g‖ ≤ ‖g‖ := by
    intro t ht g
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      W.UFK10S.PeriodicZeroGrowthStatement_holds ι L κ hκ H hH Q hpair hz t ht g
  have hRf : ‖semigroupLaplace Q f‖ ≤ ‖f‖ := W.UFK27S.laplace_norm_le_of_contraction Q hnorm f
    (laplace_integrable κ hκ H hH Q hpair hnorm f le_rfl)
  refine ⟨W.HFKA06.jetScale (fun i => Real.sqrt (κ i)) u, ⟨u, hu, rfl⟩, ?_, ?_⟩
  · rw [W.HFKA06.scalar_jetScale, hus]
  · rw [W.HFKA06.jetScale_norm_sq κ (fun i => (hκ i).le), hus]
    have h1 : ‖(semigroupLaplace (E := physicalSpace (periodicFormDomain ι L H)) Q f :
        PeriodicL2 ι L)‖ ^ 2 ≤ ‖f‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hRf
    nlinarith

end SFLean.Full.W.UFK27O
