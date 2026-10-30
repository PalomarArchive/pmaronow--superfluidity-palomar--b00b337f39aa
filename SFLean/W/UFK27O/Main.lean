module

public import SFLean.W.UFK27O.Convergence
public import SFLean.W.UFK06S.PeriodicZeroPairing

@[expose] public section

/-! The periodic Laplace lift: the discounted killed evolution lands in the closed
weighted periodic core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK27O

open Operators Contrib.BHYP Contrib.HFKA

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

theorem semigroupLaplace_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (K : ℝ → E →L[ℂ] E) (a b : E)
    (ha : IntegrableOn (OAI.HardSphere.laplaceIntegrand K a) (Ioi (0 : ℝ)))
    (hb : IntegrableOn (OAI.HardSphere.laplaceIntegrand K b) (Ioi (0 : ℝ))) :
    OAI.HardSphere.semigroupLaplace K a - OAI.HardSphere.semigroupLaplace K b =
      OAI.HardSphere.semigroupLaplace K (a - b) := by
  unfold OAI.HardSphere.semigroupLaplace
  rw [← integral_sub ha hb]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [OAI.HardSphere.laplaceIntegrand, map_sub, smul_sub]

theorem inner_laplace_tendsto (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    {G : Set (Periodic ι L)} (hG : IsOpen G)
    (P : ℝ → physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      physicalSpace (periodicFormDomain ι L G))
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P)
    (hheat : Contrib.HFKA05.HeatEvolutionStatement P 0) (m : ℕ) (g : PeriodicL2 ι L)
    (hgn : ∀ n : ℕ, g ∈ physicalSpace (periodicFormDomain ι L (W.UFK27S.periodicInner G (n + m))))
    (hgG : g ∈ physicalSpace (periodicFormDomain ι L G))
    (Q : ∀ n : ℕ, ℝ → physicalSpace (periodicFormDomain ι L (W.UFK27S.periodicInner G (n + m)))
      →L[ℂ] physicalSpace (periodicFormDomain ι L (W.UFK27S.periodicInner G (n + m))))
    (hQ : ∀ n, Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L (W.UFK27S.periodicInner G (n + m)))
      (periodicKernel ι L κ (W.UFK27S.periodicInner G (n + m)) (fun _ => 0)) (Q n))
    (hQz : ∀ n t, t ≤ 0 → Q n t = 1) (v : PeriodicL2 ι L) :
    Tendsto (fun n => inner ℂ v (OAI.HardSphere.semigroupLaplace
        (E := physicalSpace (periodicFormDomain ι L (W.UFK27S.periodicInner G (n + m)))) (Q n)
        ⟨g, hgn n⟩ : PeriodicL2 ι L))
      atTop (𝓝 (inner ℂ v (OAI.HardSphere.semigroupLaplace
        (E := physicalSpace (periodicFormDomain ι L G)) P ⟨g, hgG⟩ : PeriodicL2 ι L))) := by
  letI : ∀ n, CompleteSpace (physicalSpace (periodicFormDomain ι L
      (W.UFK27S.periodicInner G (n + m)))) := fun n =>
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  letI : CompleteSpace (physicalSpace (periodicFormDomain ι L G)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hHn (n : ℕ) := W.UFK27S.periodicInner_open G (n + m)
  have hnormQ (n : ℕ) : ∀ t, 0 ≤ t → ∀ h, ‖Q n t h‖ ≤ ‖h‖ := by
    intro t ht h
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      W.UFK10S.PeriodicZeroGrowthStatement_holds ι L κ hκ _ (hHn n) (Q n) (hQ n) (hQz n) t ht h
  have hnormP : ∀ t, 0 ≤ t → ∀ h, ‖P t h‖ ≤ ‖h‖ := by
    intro t ht h
    simpa only [zero_mul, Real.exp_zero, one_mul] using hheat.2.2.2.2 t ht h
  rw [inner_laplace P ⟨g, hgG⟩
    (OAI.HardSphere.laplaceIntegrand_integrable P hheat.2.2.1 hnormP ⟨g, hgG⟩ 0)]
  have hrw (n : ℕ) := inner_laplace (Q n) ⟨g, hgn n⟩
    (laplace_integrable κ hκ _ (hHn n) (Q n) (hQ n) (hnormQ n) ⟨g, hgn n⟩ le_rfl) v
  refine Tendsto.congr (fun n => (hrw n).symm) ?_
  apply tendsto_integral_of_dominated_convergence (fun t => Real.exp (-t) * (‖v‖ * ‖g‖))
  · intro n
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))
      |>.aestronglyMeasurable.mul (weak_measurable κ hκ _ (hHn n) (Q n) (hQ n) ⟨g, hgn n⟩ v)
  · exact (integrableOn_exp_neg_Ioi 0).mul_const _
  · intro n
    apply Eventually.of_forall
    intro t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hg : ‖(⟨g, hgn n⟩ : physicalSpace (periodicFormDomain ι L
        (W.UFK27S.periodicInner G (n + m))))‖ = ‖g‖ := Submodule.coe_norm _
    rw [← Submodule.coe_norm, ← hg]
    rcases le_or_gt t 0 with ht | ht
    · rw [hQz n t ht]
      exact le_rfl
    · exact hnormQ n t ht.le _
  · rw [ae_restrict_iff' measurableSet_Ioi]
    apply Eventually.of_forall
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    apply Tendsto.const_mul
    have he (n : ℕ) := inner_represented κ hκ _ (hHn n) (Q n) (hQ n) t ht' ⟨g, hgn n⟩ v
    refine Tendsto.congr (fun n => (he n).symm) ?_
    rw [inner_represented κ hκ G hG P hpair t ht' ⟨g, hgG⟩ v]
    exact (W.UFK27S.kernelPair_inner_integral_tendsto hG κ hκ ⟨t, ht'⟩ g v).comp
      (tendsto_add_atTop_nat m)

/-- The lift for inputs supported in an inner domain. -/
theorem inner_input_lift (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    {G : Set (Periodic ι L)} (hG : IsOpen G)
    (P : ℝ → physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      physicalSpace (periodicFormDomain ι L G))
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P)
    (hheat : Contrib.HFKA05.HeatEvolutionStatement P 0) (m : ℕ) (g : PeriodicL2 ι L)
    (hgn : ∀ n : ℕ, g ∈ physicalSpace (periodicFormDomain ι L (W.UFK27S.periodicInner G (n + m))))
    (hgG : g ∈ physicalSpace (periodicFormDomain ι L G)) :
    ∃ w : W.HFKA06.weightedCore ι L κ G,
      scalar (w : FormJet (PeriodicL2 ι L) ι) = (OAI.HardSphere.semigroupLaplace
        (E := physicalSpace (periodicFormDomain ι L G)) P ⟨g, hgG⟩ : PeriodicL2 ι L) ∧
      ‖w‖ ^ 2 ≤ (1 + 4 * Real.exp 1) * ‖g‖ ^ 2 := by
  choose Q hQ hQz using fun n : ℕ => W.UFK06S.PeriodicZeroPairingStatement_holds ι L κ hκ
    (W.UFK27S.periodicInner G (n + m)) (W.UFK27S.periodicInner_open G (n + m))
  have hlift (n : ℕ) := inner_laplace_weighted κ hκ hG
    (W.UFK27S.periodicInner_open G (n + m)) (W.UFK27S.periodicInner_closure_subset G (n + m))
    (Q n) (hQ n) (hQz n) ⟨g, hgn n⟩
  choose u hu hus hub using hlift
  have hB : 0 ≤ (1 + 4 * Real.exp 1) * ‖g‖ ^ 2 := by positivity
  have hub' (n : ℕ) : ‖u n‖ ^ 2 ≤ (1 + 4 * Real.exp 1) * ‖g‖ ^ 2 := by
    have h := hub n
    have hg : ‖(⟨g, hgn n⟩ : physicalSpace (periodicFormDomain ι L
        (W.UFK27S.periodicInner G (n + m))))‖ = ‖g‖ := Submodule.coe_norm _
    rwa [hg] at h
  apply lift_of_scalar_weak_tendsto κ hκ G _ u hu _ hB hub'
  intro v
  refine Tendsto.congr (fun n => ?_)
    (inner_laplace_tendsto κ hκ hG P hpair hheat m g hgn hgG Q hQ hQz v)
  rw [hus n]

/-- The lift for every physical input. -/
theorem laplace_weighted_lift (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    {G : Set (Periodic ι L)} (hG : IsOpen G)
    (P : ℝ → physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      physicalSpace (periodicFormDomain ι L G))
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P)
    (hheat : Contrib.HFKA05.HeatEvolutionStatement P 0)
    (f : physicalSpace (periodicFormDomain ι L G)) :
    ∃ w : W.HFKA06.weightedCore ι L κ G,
      scalar (w : FormJet (PeriodicL2 ι L) ι) = (OAI.HardSphere.semigroupLaplace
        (E := physicalSpace (periodicFormDomain ι L G)) P f : PeriodicL2 ι L) := by
  letI : CompleteSpace (physicalSpace (periodicFormDomain ι L G)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hnormP : ∀ t, 0 ≤ t → ∀ h, ‖P t h‖ ≤ ‖h‖ := by
    intro t ht h
    simpa only [zero_mul, Real.exp_zero, one_mul] using hheat.2.2.2.2 t ht h
  let gm (m : ℕ) : PeriodicL2 ι L :=
    (W.UFK27S.projectInput (W.UFK27S.periodicInner G m) (f : PeriodicL2 ι L) : PeriodicL2 ι L)
  have hgm (m : ℕ) : gm m ∈ physicalSpace (periodicFormDomain ι L
      (W.UFK27S.periodicInner G m)) :=
    (W.UFK27S.projectInput (W.UFK27S.periodicInner G m) (f : PeriodicL2 ι L)).property
  have hgn (m n : ℕ) : gm m ∈ physicalSpace (periodicFormDomain ι L
      (W.UFK27S.periodicInner G (n + m))) :=
    W.UFK27S.periodicPhysicalSpace_mono
      (W.UFK27S.periodicInner_mono G (Nat.le_add_left m n)) (hgm m)
  have hgG (m : ℕ) : gm m ∈ physicalSpace (periodicFormDomain ι L G) :=
    W.UFK27S.periodicPhysicalSpace_mono (W.UFK27S.periodicInner_subset G m) (hgm m)
  have hlift (m : ℕ) := inner_input_lift κ hκ hG P hpair hheat m (gm m) (hgn m) (hgG m)
  choose w hws hwb using hlift
  have hB : 0 ≤ (1 + 4 * Real.exp 1) * ‖(f : PeriodicL2 ι L)‖ ^ 2 := by positivity
  have hbound (m : ℕ) : ‖(w m : FormJet (PeriodicL2 ι L) ι)‖ ^ 2 ≤
      (1 + 4 * Real.exp 1) * ‖(f : PeriodicL2 ι L)‖ ^ 2 := by
    apply (hwb m).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hp := W.UFK27S.projectInput_norm_le (W.UFK27S.periodicInner G m) (f : PeriodicL2 ι L)
    rw [Submodule.coe_norm] at hp
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hp
  have hconv : Tendsto gm atTop (𝓝 (f : PeriodicL2 ι L)) :=
    W.UFK27S.projectInput_inner_tendsto hG f
  have hlim : Tendsto (fun m => scalar (w m : FormJet (PeriodicL2 ι L) ι)) atTop
      (𝓝 (OAI.HardSphere.semigroupLaplace
        (E := physicalSpace (periodicFormDomain ι L G)) P f : PeriodicL2 ι L)) := by
    refine Tendsto.congr (fun m => (hws m).symm) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_iff_norm_sub_tendsto_zero.mp hconv)
    intro m
    have hi (x : physicalSpace (periodicFormDomain ι L G)) :=
      OAI.HardSphere.laplaceIntegrand_integrable P hheat.2.2.1 hnormP x 0
    rw [← Submodule.coe_sub, ← Submodule.coe_norm,
      semigroupLaplace_sub P _ _ (hi _) (hi _)]
    refine (OAI.HardSphere.semigroupLaplace_norm_le P hheat.2.2.1 hnormP _).trans
      (le_of_eq ?_)
    rw [Submodule.coe_norm, Submodule.coe_sub]
  obtain ⟨v, hv, _⟩ := W.UFK27S.lift_of_scalar_tendsto κ hκ G _
    (fun m => (w m : FormJet (PeriodicL2 ι L) ι)) (fun m => (w m).property) _ hB hbound hlim
  exact ⟨v, hv⟩

theorem PeriodicLaplaceLiftStatement_holds :
    SFLean.Full.Contrib.UFK.PeriodicLaplaceLiftStatement := by
  intro ι _ _ L κ hκ G hG P hpair hheat f
  obtain ⟨w, hw⟩ := laplace_weighted_lift κ hκ hG P hpair hheat f
  exact ⟨w, Subtype.ext hw⟩

end SFLean.Full.W.UFK27O
