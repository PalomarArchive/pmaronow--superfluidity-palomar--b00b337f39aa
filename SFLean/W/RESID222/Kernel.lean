module

public import SFLean.Full.Contrib.RESID222.TraceNodes
public import SFLean.W.DEDUP12.BaseCases
public import SFLean.W.THW005.FormDomain
public import SFLean.W.THW079.Configuration
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID222
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID222

theorem splitKernel_nonneg {g : Geometry} {h : HeatKernelData g}
    (hh : KernelPositivityStatement g h) {r t : ℝ} {j : ℕ} {W : Point → ℝ}
    (hr : 0 < r) (ht : 0 < t) (hW : boundedField W) (X Y : Config j) :
    0 ≤ splitKernel g h r j W t X Y := by
  apply integral_nonneg
  intro Z
  exact mul_nonneg ((hh r j W (t/2) hr hW (by positivity)).2 X Z)
    ((hh r j W (t/2) hr hW (by positivity)).2 Z Y)

theorem splitKernel_permutation_measurable {g : Geometry} {h : HeatKernelData g}
    (hh : KernelPositivityStatement g h) {r t : ℝ} {j : ℕ} {W : Point → ℝ}
    (hr : 0 < r) (ht : 0 < t) (hW : boundedField W) (π : Equiv.Perm (Fin j)) :
    Measurable (fun X : Config j =>
      splitKernel g h r j W t X (fun i => X (π i))) := by
  let _ := THW079.configLaw_sigmaFinite g j
  have hm := (hh r j W (t/2) hr hW (by positivity)).1
  have hf : Measurable (fun Z : Config j × Config j =>
      h.labelled r j W (t/2) Z.1 Z.2 *
        h.labelled r j W (t/2) Z.2 (fun i => Z.1 (π i))) := by
    exact hm.mul (hm.comp (measurable_snd.prodMk
      (measurable_pi_iff.mpr fun i => (measurable_pi_apply (π i)).comp measurable_fst)))
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem labelled_zero_of_no_unit {g : Geometry} {r : ℝ} {j : ℕ}
    (hempty : ¬ ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1)
    (u : Jet g j) (hu : u ∈ formDomain g r j univ false) : u = 0 := by
  have hz : u.1 = 0 := by
    by_contra hn
    have hnorm : ‖u.1‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    have hmem : ((‖u.1‖⁻¹ : ℝ) : ℂ) • u ∈ formDomain g r j univ false :=
      (THW005.domainSubmodule g r j univ false).smul_mem _ hu
    apply hempty
    refine ⟨((‖u.1‖⁻¹ : ℝ) : ℂ) • u, hmem, ?_⟩
    change ‖((‖u.1‖⁻¹ : ℝ) : ℂ) • u.1‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm]
  exact Prod.ext hz (THW021.form_derivative_zero_of_scalar_zero g r j univ false u hu hz)

theorem distinguishedPartition_eq_zero_of_no_labelled_unit (p : Parameters)
    (n : ℕ) (W : Point → ℝ)
    (hempty : ¬ ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false,
      ‖u.1‖ = 1) : distinguishedPartition p (n+1) W = 0 := by
  have hz (k : ℕ) : minmaxOn (distinguishedDomain p.geometry (radius p) n)
      (fieldEnergy W) k = ⊤ := by
    apply DEDUP12.minmaxOn_eq_top_of_zero_domain
    intro u hu
    exact labelled_zero_of_no_unit hempty u hu.1
  rw [distinguishedPartition, ite_eq_right (Nat.succ_ne_zero n)]
  change (∑' k, heatWeight p.T (minmaxOn
    (distinguishedDomain p.geometry (radius p) n) (fieldEnergy W) k)) = 0
  simp only [hz, heatWeight, ↓reduceIte, tsum_zero]

theorem oldLabelTrace_eq_zero_of_no_labelled_unit (p : Parameters)
    (hp : parametersValid p) (h : HeatKernelData p.geometry)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (n : ℕ) (W : Point → ℝ) (hW : boundedField W)
    (hempty : ¬ ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false,
      ‖u.1‖ = 1) : SFLean.Full.Contrib.DEDUP12.oldLabelTrace p h n W = 0 := by
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹/2 := div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)
  have hzero := ((hres.2 (radius p) (n+1) W hr (by omega) hW).2.1 hempty)
    (p.T⁻¹/2) ht
  have hs (π : Equiv.Perm (Fin n)) :
      (∫⁻ X : Config (n+1), ENNReal.ofReal
        (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X
          (fun i => X (ARM.fixZero n π i))) ∂configLaw p.geometry (n+1)) = 0 := by
    apply (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
    filter_upwards [hzero] with X hX
    have hz : splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X
        (fun i => X (ARM.fixZero n π i)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hX] with Y hY
      simp only [hY, zero_mul, Pi.zero_apply]
    rw [hz, ENNReal.ofReal_zero]
  simp only [SFLean.Full.Contrib.DEDUP12.oldLabelTrace, hs, Finset.sum_const_zero,
    mul_zero]

theorem distinguishedMinmaxTrace_of_no_labelled_unit (p : Parameters)
    (hp : parametersValid p) (h : HeatKernelData p.geometry)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (n : ℕ) (W : Point → ℝ) (hW : boundedField W)
    (hempty : ¬ ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false,
      ‖u.1‖ = 1) :
    distinguishedPartition p (n+1) W = SFLean.Full.Contrib.DEDUP12.oldLabelTrace p h n W := by
  rw [distinguishedPartition_eq_zero_of_no_labelled_unit p n W hempty,
    oldLabelTrace_eq_zero_of_no_labelled_unit p hp h hres n W hW hempty]

theorem oldLabelTrace_eq_lintegral_diagonal (p : Parameters) (hp : parametersValid p)
    (h : HeatKernelData p.geometry) (hh : KernelPositivityStatement p.geometry h)
    (n : ℕ) (W : Point → ℝ) (hW : boundedField W) :
    SFLean.Full.Contrib.DEDUP12.oldLabelTrace p h n W =
      ∫⁻ X, ENNReal.ofReal (oldLabelSplitDiagonal p h n W X)
        ∂configLaw p.geometry (n+1) := by
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹ := inv_pos.mpr hp.2.2.2.1
  have hm (π : Equiv.Perm (Fin n)) :=
    (splitKernel_permutation_measurable hh hr ht hW (ARM.fixZero n π)).ennreal_ofReal
  have hn (X : Config (n+1)) (π : Equiv.Perm (Fin n)) :=
    splitKernel_nonneg hh hr ht hW X (fun i => X (ARM.fixZero n π i))
  symm
  simp only [oldLabelSplitDiagonal,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg (Nat.factorial n))),
    ENNReal.ofReal_sum_of_nonneg (fun π _ => hn _ π)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun π _ => hm π)]
  rfl

end SFLean.Full.W.RESID222
