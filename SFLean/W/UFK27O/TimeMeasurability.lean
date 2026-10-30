module

public import SFLean.W.UFK27O.Characters
public import SFLean.W.UFK07S.KernelAction
public import SFLean.W.HFKA06.KernelMeasurability
public import OAI.Analysis.HardSphere.Comparison.LaplaceIntegrand

@[expose] public section

/-! Time measurability of a represented killed evolution, and integrability of its
Laplace integrand.  No time continuity is used. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK27O

open Operators Contrib.BHYP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Length}

/-- Positive durations, extended to every real time. -/
def durationOf (t : ℝ) : Defs.Paths.Duration :=
  ⟨if 0 < t then t else 1, by split_ifs with h; exacts [h, one_pos]⟩

theorem measurable_durationOf : Measurable durationOf :=
  (Measurable.ite measurableSet_Ioi measurable_id measurable_const).subtype_mk

theorem durationOf_of_pos {t : ℝ} (ht : 0 < t) : durationOf t = ⟨t, ht⟩ :=
  Subtype.ext (if_pos ht)

theorem measurable_bridgePath_time (κ : ι → ℝ) :
    Measurable (fun z : (Defs.Paths.Duration × (Euclidean ι × Euclidean ι)) ×
        (ι → Defs.Paths.Noise) =>
      HFKA.periodicBridgePath ι L κ z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let F (z : (Defs.Paths.Duration × (Euclidean ι × Euclidean ι)) ×
      (ι → C(Defs.Paths.Time, ℝ))) : C(Defs.Paths.Time, Periodic ι L) :=
    ⟨fun s => periodicProject ι L (fun i => z.1.2.1 i + s.val*(z.1.2.2 i-z.1.2.1 i) +
      Real.sqrt (2*κ i*z.1.1.val)*z.2 i s), by unfold periodicProject; fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ((Defs.Paths.Duration × (Euclidean ι × Euclidean ι)) ×
      (ι → C(Defs.Paths.Time, ℝ))) × Defs.Paths.Time =>
      fun i => ((z.1.1.2.1 i + z.2.val*(z.1.1.2.2 i-z.1.1.2.1 i) +
        Real.sqrt (2*κ i*z.1.1.1.val)*z.1.2 i z.2 : ℝ) : AddCircle L.val))
    fun_prop
  exact hF.measurable.comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
    Defs.Paths.measurable_bridge.comp ((measurable_pi_apply i).comp measurable_snd)))

open scoped Classical in
theorem measurable_survivalExpectation_time (κ : ι → ℝ) (H : Set (Periodic ι L))
    (hH : IsOpen H) :
    Measurable (fun z : Defs.Paths.Duration × (Euclidean ι × Euclidean ι) =>
      ∫ noise, pathWeight H (fun _ => 0) z.1
        (HFKA.periodicBridgePath ι L κ z.1 z.2.1 z.2.2 noise) ∂bridgeNoiseLaw ι) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hS : MeasurableSet {p : C(Defs.Paths.Time, Periodic ι L) | ∀ s, p s ∈ H} := by
    simpa only [range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset hH).measurableSet
  have hW : Measurable (fun p : C(Defs.Paths.Time, Periodic ι L) =>
      if ∀ s, p s ∈ H then (1 : ℝ) else 0) :=
    Measurable.ite hS measurable_const measurable_const
  have h := hW.comp (measurable_bridgePath_time (L := L) κ)
  simp_rw [HFKA.pathWeight_zero]
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_periodicMass_time (κ : ι → ℝ) (H : Set (Periodic ι L)) (hH : IsOpen H) :
    Measurable (fun z : Defs.Paths.Duration × (Periodic ι L × Periodic ι L) =>
      periodicMass ι L κ H (fun _ => 0) z.1 z.2.1 z.2.2) := by
  have hg : Measurable (fun z : Defs.Paths.Duration × (Euclidean ι × Euclidean ι) =>
      gaussianDensity ι κ z.1 z.2.1 z.2.2) := by
    unfold gaussianDensity
    apply Finset.measurable_prod
    intro i _
    have hr : Measurable (fun z : Defs.Paths.Duration × (Euclidean ι × Euclidean ι) =>
        (4 * Real.pi * κ i * z.1.val) ^ (-1 / 2 : ℝ)) :=
      (by fun_prop : Measurable (fun z : Defs.Paths.Duration × (Euclidean ι × Euclidean ι) =>
        4 * Real.pi * κ i * z.1.val)).pow_const _
    exact hr.mul (by fun_prop)
  have hrep := HFKA06.measurable_periodicRepresentative ι L
  unfold periodicMass
  apply Measurable.tsum
  intro k
  have hlift : Measurable (fun z : Defs.Paths.Duration × (Periodic ι L × Periodic ι L) =>
      (z.1, (WithLp.toLp 2 (periodicRepresentative ι L z.2.1),
        WithLp.toLp 2 (fun i => periodicRepresentative ι L z.2.2 i + L.val*(k i : ℝ))))) := by
    apply measurable_fst.prodMk
    apply Measurable.prodMk
    · exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp (hrep.comp (measurable_fst.comp measurable_snd))
    · apply (WithLp.measurable_toLp 2 (ι → ℝ)).comp
      exact Measurable.of_eval fun i =>
        (((measurable_pi_apply i).comp hrep).comp (measurable_snd.comp measurable_snd)).add_const _
  exact ((hg.mul (measurable_survivalExpectation_time κ H hH)).comp hlift).ennreal_ofReal

theorem measurable_periodicKernel_time (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (H : Set (Periodic ι L)) (hH : IsOpen H) :
    Measurable (fun z : ℝ × (Periodic ι L × Periodic ι L) =>
      periodicKernel ι L κ H (fun _ => 0) (durationOf z.1) z.2.1 z.2.2) := by
  simp_rw [HFKA06.periodicKernel_zero_eq ι L κ hκ H hH]
  exact Complex.measurable_ofReal.comp
    (((measurable_periodicMass_time κ H hH).comp
      (measurable_durationOf.prodMap measurable_id)).ennreal_toReal)

/-- The represented operator acts by its kernel against every ambient vector. -/
theorem inner_represented (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (H : Set (Periodic ι L)) (hH : IsOpen H)
    (P : ℝ → physicalSpace (periodicFormDomain ι L H) →L[ℂ]
      physicalSpace (periodicFormDomain ι L H))
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L H) (periodicKernel ι L κ H (fun _ => 0)) P)
    (t : ℝ) (ht : 0 < t) (f : physicalSpace (periodicFormDomain ι L H))
    (v : PeriodicL2 ι L) :
    inner ℂ v (P t f : PeriodicL2 ι L) =
      ∫ z, kernelPair (periodicLaw ι L) (periodicKernel ι L κ H (fun _ => 0) ⟨t, ht⟩)
        f v z ∂((periodicLaw ι L).prod (periodicLaw ι L)) := by
  letI := HFKA06.periodicLaw_finite ι L
  rw [L2.inner_def, integral_prod _
    (HFKA06.kernelPair_zero_integrable ι L κ hκ H hH ⟨t, ht⟩ f v)]
  apply integral_congr_ae
  filter_upwards [UFK07S.represented_kernel_action κ hκ H hH P hpair t ht f] with x hx
  rw [hx, RCLike.inner_apply, starRingEnd_apply]
  dsimp only [UFK07S.kernelAction]
  rw [mul_comm, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by simp only [kernelPair]; ring

theorem weak_measurable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (H : Set (Periodic ι L)) (hH : IsOpen H)
    (P : ℝ → physicalSpace (periodicFormDomain ι L H) →L[ℂ]
      physicalSpace (periodicFormDomain ι L H))
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L H) (periodicKernel ι L κ H (fun _ => 0)) P)
    (f : physicalSpace (periodicFormDomain ι L H)) (v : PeriodicL2 ι L) :
    AEStronglyMeasurable (fun t => inner ℂ v (P t f : PeriodicL2 ι L))
      (volume.restrict (Ioi (0 : ℝ))) := by
  letI := HFKA06.periodicLaw_finite ι L
  have hm : Measurable (fun p : ℝ × (Periodic ι L × Periodic ι L) =>
      kernelPair (periodicLaw ι L)
        (periodicKernel ι L κ H (fun _ => 0) (durationOf p.1)) f v p.2) := by
    unfold kernelPair
    exact ((Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable v).measurable.comp (measurable_fst.comp measurable_snd))).mul
      (measurable_periodicKernel_time κ hκ H hH)).mul
        ((Lp.stronglyMeasurable (f : PeriodicL2 ι L)).measurable.comp
          (measurable_snd.comp measurable_snd))
  have hs := hm.stronglyMeasurable.integral_prod_right'
    (ν := (periodicLaw ι L).prod (periodicLaw ι L))
  refine hs.aestronglyMeasurable.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  apply Eventually.of_forall
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  change (∫ y, kernelPair (periodicLaw ι L)
      (periodicKernel ι L κ H (fun _ => 0) (durationOf t)) f v y
        ∂((periodicLaw ι L).prod (periodicLaw ι L))) = inner ℂ v (P t f : PeriodicL2 ι L)
  rw [inner_represented κ hκ H hH P hpair t ht' f v, durationOf_of_pos ht']

/-- Weak measurability gives strong measurability, via the character basis. -/
theorem strong_measurable_of_weak {S : Submodule ℂ (PeriodicL2 ι L)}
    [S.HasOrthogonalProjection] {μ : Measure ℝ} (F : ℝ → S)
    (hF : ∀ v : PeriodicL2 ι L,
      AEStronglyMeasurable (fun t => inner ℂ v (F t : PeriodicL2 ι L)) μ) :
    AEStronglyMeasurable F μ := by
  let b := charBasis ι L
  have hpart (s : Finset (ι → ℤ)) : AEStronglyMeasurable
      (fun t => ∑ k ∈ s, inner ℂ (b k) (F t : PeriodicL2 ι L) • b k) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hF (b k)).smul_const _
  have hlim : ∀ t, Tendsto (fun s : Finset (ι → ℤ) =>
      ∑ k ∈ s, inner ℂ (b k) (F t : PeriodicL2 ι L) • b k) atTop
        (𝓝 (F t : PeriodicL2 ι L)) := by
    intro t
    have h := b.hasSum_repr (F t : PeriodicL2 ι L)
    simp only [b.repr_apply_apply] at h
    exact h
  have hcoe : AEStronglyMeasurable (fun t => (F t : PeriodicL2 ι L)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hpart (Eventually.of_forall hlim)
  have hproj := S.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable hcoe
  refine hproj.congr (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem strong_measurable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (H : Set (Periodic ι L)) (hH : IsOpen H)
    (P : ℝ → physicalSpace (periodicFormDomain ι L H) →L[ℂ]
      physicalSpace (periodicFormDomain ι L H))
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L H) (periodicKernel ι L κ H (fun _ => 0)) P)
    (f : physicalSpace (periodicFormDomain ι L H)) :
    AEStronglyMeasurable (fun t => P t f) (volume.restrict (Ioi (0 : ℝ))) := by
  letI : CompleteSpace (physicalSpace (periodicFormDomain ι L H)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact strong_measurable_of_weak (fun t => P t f) (weak_measurable κ hκ H hH P hpair f)

theorem laplace_integrable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (H : Set (Periodic ι L)) (hH : IsOpen H)
    (P : ℝ → physicalSpace (periodicFormDomain ι L H) →L[ℂ]
      physicalSpace (periodicFormDomain ι L H))
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L H) (periodicKernel ι L κ H (fun _ => 0)) P)
    (hnorm : ∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ ‖g‖)
    (f : physicalSpace (periodicFormDomain ι L H)) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (OAI.HardSphere.laplaceIntegrand P f) (Ioi a) := by
  have hsub : Ioi a ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ha
  have hm : AEStronglyMeasurable (OAI.HardSphere.laplaceIntegrand P f)
      (volume.restrict (Ioi a)) := by
    have h0 := ((strong_measurable κ hκ H hH P hpair f).mono_measure
      (Measure.restrict_mono hsub le_rfl))
    have he := (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.smul h0
    refine he.congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    apply Eventually.of_forall
    intro t ht
    simp only [OAI.HardSphere.laplaceIntegrand, Function.comp_apply, Pi.smul_apply]
    rw [max_eq_right (ha.trans (le_of_lt ht))]
    rfl
  refine ((integrableOn_exp_neg_Ioi a).mul_const ‖f‖).mono' hm ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  apply Eventually.of_forall
  intro t _
  simp only [OAI.HardSphere.laplaceIntegrand]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hnorm _ (le_max_left _ _) f) (Real.exp_nonneg _)

end SFLean.Full.W.UFK27O
