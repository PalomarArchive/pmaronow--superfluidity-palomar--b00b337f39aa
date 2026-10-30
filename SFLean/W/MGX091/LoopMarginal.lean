module

public import SFLean.W.SLW041.ContainerKernel
public import SFLean.W.SLW041.Loops
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.MGX091
open SFLean.Full.Defs.Paths

attribute [local irreducible] euclideanBridge normalizedEuclideanBridge

def killed (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (s : Duration)
    (X Y : Start N) : ℝ≥0∞ :=
  euclideanBridge N s X Y (containerSurvives N L a Ω)

theorem measurable_killed (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s : Duration) :
    Measurable (fun p : Start N × Start N => killed N L a Ω s p.1 p.2) := by
  exact (Measure.measurable_coe
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet).comp
      (SFLean.Full.W.PATH024.measurable_euclideanBridge N s)

theorem split_position (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s t : Duration) (X Z : Start N)
    (E : Set (Start N)) (hE : MeasurableSet E) :
    euclideanBridge N (addDuration s t) X Z
      {x | x (prefixTime s t oneTime) ∈ E ∧ x ∈ containerSurvives N L a Ω} =
      ∫⁻ Y in E, killed N L a Ω s X Y * killed N L a Ω t Y Z
        ∂configurationLebesgue N := by
  let B := containerSurvives N L a Ω
  have hB : MeasurableSet B :=
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
  let F : Set (Start N × (ContainerPath N × ContainerPath N)) := E ×ˢ (B ×ˢ B)
  have hF : MeasurableSet F := hE.prod (hB.prod hB)
  have hpre : splitEuclidean N s t ⁻¹' F =
      {x | x (prefixTime s t oneTime) ∈ E ∧ x ∈ B} := by
    ext x
    change (_ ∧ (_ ∧ _)) ↔ _
    rw [← SFLean.Full.W.SLW041.container_split_survives_iff N L a Ω s t x]
    rfl
  have hleft : Measurable (fun Y => euclideanBridge N s X Y) :=
    (SFLean.Full.W.PATH024.measurable_euclideanBridge N s).of_uncurry_left
  have hright : Measurable (fun Y => euclideanBridge N t Y Z) :=
    (SFLean.Full.W.PATH024.measurable_euclideanBridge N t).of_uncurry_right
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge N s X Y) :=
    fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite N s X Y
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge N t Y Z) :=
    fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite N t Y Z
  have hprod := SFLean.Full.W.PATH012.measurable_family_prod hleft hright
    (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite N s X Y)
    (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite N t Y Z)
  have hatt := SFLean.Full.W.PATH012.measurable_family_attach hprod (fun _ => inferInstance)
  have he := congrArg (fun μ : Measure (Start N × (ContainerPath N × ContainerPath N)) => μ F)
    (SFLean.Full.W.PATH018.euclidean_split N s t X Z)
  change (Measure.map (splitEuclidean N s t) _) F =
    ((configurationLebesgue N).bind (fun Y =>
      ((euclideanBridge N s X Y).prod (euclideanBridge N t Y Z)).map (Prod.mk Y))) F at he
  rw [Measure.map_apply (SFLean.Full.W.PATH012.continuous_splitEuclidean N s t).measurable hF,
    hpre, Measure.bind_apply hF hatt.aemeasurable] at he
  rw [he, ← lintegral_indicator hE]
  apply lintegral_congr
  intro Y
  rw [Measure.map_apply measurable_prodMk_left hF]
  by_cases hY : Y ∈ E
  · simp [F, hY, B, killed, Measure.prod_prod]
  · simp [F, hY]

theorem raw_evaluation (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (β : Duration) (u : Time)
    (E : Set (Start N)) (hE : MeasurableSet E) :
    (rawContainerBose N L a Ω β).map (fun z => z.2 u) E =
      (N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin N),
        ∫⁻ X in containerAllowed N L a Ω,
          euclideanBridge N β X (fun i => X (π i))
            {x | x u ∈ E ∧ x ∈ containerSurvives N L a Ω}
          ∂configurationLebesgue N := by
  classical
  have hu : Measurable (fun z : ContainerSample N => z.2 u) :=
    (ContinuousMap.measurable_eval u).comp measurable_snd
  have hB := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
  rw [Measure.map_apply hu hE, rawContainerBose, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hu hE), Measure.sum_apply_of_countable, tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hS : MeasurableSet {s : ContainerSample N | s.2 ∈ containerSurvives N L a Ω} :=
    hB.preimage measurable_snd
  rw [containerSectorLaw, Measure.bind_apply ((hu hE).inter hS)
    (SFLean.Full.W.PATH005.measurable_container_kernel N β π).aemeasurable]
  apply lintegral_congr
  intro X
  rw [Measure.map_apply measurable_prodMk_left ((hu hE).inter hS)]
  rfl

theorem split_position_restrict (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s t : Duration) (X Z : Start N)
    (E : Set (Start N)) (hE : MeasurableSet E) :
    euclideanBridge N (addDuration s t) X Z
      {x | x (prefixTime s t oneTime) ∈ E ∧ x ∈ containerSurvives N L a Ω} =
      ∫⁻ Y in E, killed N L a Ω s X Y * killed N L a Ω t Y Z
        ∂(configurationLebesgue N).restrict (containerAllowed N L a Ω) := by
  rw [split_position N L a Ω hΩ s t X Z E hE, Measure.restrict_comm hE]
  symm
  apply setLIntegral_eq_of_support_subset
  intro Y hY
  by_contra hn
  apply hY
  change euclideanBridge N s X Y (containerSurvives N L a Ω) * _ = 0
  rw [SFLean.Full.W.SLW041.container_killed_zero_outside N L a Ω s X Y hn, zero_mul]

theorem inner_cut (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s t : Duration) (Y : Start N) (π : Equiv.Perm (Fin N)) :
    (∫⁻ X in containerAllowed N L a Ω,
      killed N L a Ω s X Y * killed N L a Ω t Y (fun i => X (π i))
        ∂configurationLebesgue N) =
      killed N L a Ω (addDuration s t) Y (fun i => Y (π i)) := by
  simp_rw [killed, SFLean.Full.W.SLW041.container_killed_permute_first N L a Ω hΩ t Y _ π]
  conv_lhs => arg 2; ext X; rw [mul_comm]
  have he : (∫⁻ X in containerAllowed N L a Ω,
      euclideanBridge N t (fun i => Y (π.symm i)) X (containerSurvives N L a Ω) *
      euclideanBridge N s X Y (containerSurvives N L a Ω) ∂configurationLebesgue N) =
      euclideanBridge N (addDuration t s) (fun i => Y (π.symm i)) Y
        (containerSurvives N L a Ω) :=
    SFLean.Full.W.SLW041.container_killed_split_restrict N L a Ω 0 hΩ t s _ Y
  rw [he]
  have hst : addDuration t s = addDuration s t := Subtype.ext (add_comm _ _)
  rw [hst]
  exact (SFLean.Full.W.SLW041.container_killed_permute_first N L a Ω hΩ
    (addDuration s t) Y Y π).symm

def diagonalWeight (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration)
    (X : Start N) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin N),
    killed N L a Ω β X (fun i => X (π i))

theorem measurable_diagonalWeight (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (β : Duration) : Measurable (diagonalWeight N L a Ω β) := by
  unfold diagonalWeight
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  exact (measurable_killed N L a Ω hΩ β).comp
    (measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (π i)))

theorem raw_interior_marginal (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s t : Duration) :
    (rawContainerBose N L a Ω (addDuration s t)).map
      (fun z => z.2 (prefixTime s t oneTime)) =
      ((configurationLebesgue N).restrict (containerAllowed N L a Ω)).withDensity
        (diagonalWeight N L a Ω (addDuration s t)) := by
  classical
  letI : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  letI : SigmaFinite (configurationLebesgue N) := by unfold configurationLebesgue; infer_instance
  ext E hE
  rw [raw_evaluation N L a Ω hΩ _ _ E hE, withDensity_apply _ hE]
  simp_rw [split_position_restrict N L a Ω hΩ s t _ _ E hE]
  have hswap (π : Equiv.Perm (Fin N)) :
      (∫⁻ X in containerAllowed N L a Ω, ∫⁻ Y in E,
        killed N L a Ω s X Y * killed N L a Ω t Y (fun i => X (π i))
          ∂(configurationLebesgue N).restrict (containerAllowed N L a Ω)
          ∂configurationLebesgue N) =
      ∫⁻ Y in E, killed N L a Ω (addDuration s t) Y (fun i => Y (π i))
        ∂(configurationLebesgue N).restrict (containerAllowed N L a Ω) := by
    rw [lintegral_lintegral_swap]
    · apply lintegral_congr
      intro Y
      exact inner_cut N L a Ω hΩ s t Y π
    · exact ((measurable_killed N L a Ω hΩ s).mul
        ((measurable_killed N L a Ω hΩ t).comp
          (measurable_snd.prodMk (Measurable.of_eval fun i =>
            (measurable_pi_apply (π i)).comp measurable_fst)))).aemeasurable
  simp_rw [hswap]
  simp only [diagonalWeight]
  have hm (π : Equiv.Perm (Fin N)) : Measurable
      (fun Y => killed N L a Ω (addDuration s t) Y (fun i => Y (π i))) :=
    (measurable_killed N L a Ω hΩ _).comp
      (measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (π i)))
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun π _ => hm π))]
  congr 1
  symm
  exact lintegral_finsetSum Finset.univ (fun π _ => hm π)

theorem raw_initial_marginal (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (β : Duration) :
    (rawContainerBose N L a Ω β).map (fun z => z.2 zeroTime) =
      ((configurationLebesgue N).restrict (containerAllowed N L a Ω)).withDensity
        (diagonalWeight N L a Ω β) := by
  classical
  ext E hE
  rw [raw_evaluation N L a Ω hΩ β zeroTime E hE, withDensity_apply _ hE]
  have he (π : Equiv.Perm (Fin N)) (X : Start N) :
      euclideanBridge N β X (fun i => X (π i))
        {x | x zeroTime ∈ E ∧ x ∈ containerSurvives N L a Ω} =
      E.indicator (fun X => killed N L a Ω β X (fun i => X (π i))) X := by
    have ha : ∀ᵐ x ∂euclideanBridge N β X (fun i => X (π i)),
        x zeroTime = X ∧ x oneTime = (fun i => X (π i)) := by
      unfold euclideanBridge
      exact Measure.ae_smul_measure (OAIBridge.euclidean_endpoint N β X (fun i => X (π i))).2
        (endpointWeight N β X (fun i => X (π i)))
    by_cases hX : X ∈ E
    · rw [indicator_of_mem hX]
      apply measure_congr
      filter_upwards [ha] with x hx
      simp only [mem_setOf_eq, hx.1, hX, true_and, killed]
    · rw [indicator_of_notMem hX]
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ha] with x hx
      simp [hx.1, hX]
  simp_rw [he, lintegral_indicator hE]
  have hm (π : Equiv.Perm (Fin N)) : Measurable
      (fun X => killed N L a Ω β X (fun i => X (π i))) :=
    (measurable_killed N L a Ω hΩ _).comp
      (measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (π i)))
  simp only [diagonalWeight]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun π _ => hm π))]
  congr 1
  symm
  exact lintegral_finsetSum Finset.univ (fun π _ => hm π)

theorem raw_marginal_before_one (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (β : Duration) (u : Time) (hu : u.val < 1) :
    (rawContainerBose N L a Ω β).map (fun z => z.2 u) =
      ((configurationLebesgue N).restrict (containerAllowed N L a Ω)).withDensity
        (diagonalWeight N L a Ω β) := by
  by_cases h0 : u = zeroTime
  · subst u
    exact raw_initial_marginal N L a Ω hΩ β
  have hp : 0 < u.val := lt_of_le_of_ne u.property.1 (by
    intro h
    exact h0 (Subtype.ext h.symm))
  let s : Duration := ⟨β.val * u.val, mul_pos β.property hp⟩
  let t : Duration := ⟨β.val * (1-u.val), mul_pos β.property (sub_pos.mpr hu)⟩
  have hst : addDuration s t = β := by
    apply Subtype.ext
    change β.val * u.val + β.val * (1-u.val) = β.val
    ring
  have hcut : prefixTime s t oneTime = u := by
    apply Subtype.ext
    change β.val * u.val / (β.val * u.val + β.val * (1-u.val)) * 1 = u.val
    rw [show β.val * u.val + β.val * (1-u.val) = β.val by ring]
    field_simp [ne_of_gt β.property]
  simpa only [hst, hcut] using raw_interior_marginal N L a Ω hΩ s t

theorem normalized_marginal_before_one (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (β : Duration) (u : Time) (hu : u.val < 1) :
    (containerBose N L a Ω β).map (fun z => z.2 u) =
      (containerPartition N L a Ω β)⁻¹ •
        ((configurationLebesgue N).restrict (containerAllowed N L a Ω)).withDensity
          (diagonalWeight N L a Ω β) := by
  have hm : Measurable (fun z : ContainerSample N => z.2 u) :=
    (ContinuousMap.measurable_eval u).comp measurable_snd
  rw [containerBose, Measure.map_smul _ hm.aemeasurable,
    raw_marginal_before_one N L a Ω hΩ β u hu]

theorem ae_survives (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (β : Duration) :
    ∀ᵐ s ∂containerBose N L a Ω β, s.2 ∈ containerSurvives N L a Ω := by
  have hS : MeasurableSet {s : ContainerSample N | s.2 ∈ containerSurvives N L a Ω} :=
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet.preimage
      measurable_snd
  unfold containerBose rawContainerBose
  exact Measure.ae_smul_measure (Measure.ae_smul_measure (ae_restrict_mem hS) _) _

theorem measurable_closed (N : ℕ) :
    MeasurableSet {s | containerClosedEndpoints N s} := by
  unfold containerClosedEndpoints
  simp_rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hright : Measurable (fun s : ContainerSample N => s.2 zeroTime (s.1.val i)) := by
    apply measurable_from_prod_countable_right
    intro π
    exact (measurable_pi_apply (π.val i)).comp (ContinuousMap.measurable_eval zeroTime)
  exact measurableSet_eq_fun
    ((measurable_pi_apply i).comp ((ContinuousMap.measurable_eval oneTime).comp measurable_snd))
    hright

theorem bind_property {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (κ : A → Measure B) (hκ : AEMeasurable κ μ)
    (P : B → Prop) (hP : MeasurableSet {y | P y})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, P y) : ∀ᵐ y ∂μ.bind κ, P y := by
  rw [ae_iff]
  change (μ.bind κ) {y | P y}ᶜ = 0
  rw [Measure.bind_apply hP.compl hκ]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact h.mono fun _ hx => ae_iff.mp hx

theorem ae_closed (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration) :
    ∀ᵐ s ∂containerBose N L a Ω β, containerClosedEndpoints N s := by
  unfold containerBose rawContainerBose
  apply Measure.ae_smul_measure
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  apply Measure.ae_sum_iff.mpr
  intro π
  unfold containerSectorLaw
  apply bind_property _ _
    (SFLean.Full.W.PATH005.measurable_container_kernel N β π).aemeasurable _ (measurable_closed N)
  apply ae_of_all
  intro X
  apply (ae_map_iff measurable_prodMk_left.aemeasurable (measurable_closed N)).mpr
  have ha : ∀ᵐ x ∂euclideanBridge N β X (fun i => X (π i)),
      x zeroTime = X ∧ x oneTime = (fun i => X (π i)) := by
    unfold euclideanBridge
    exact Measure.ae_smul_measure (OAIBridge.euclidean_endpoint N β X (fun i => X (π i))).2 _
  filter_upwards [ha] with x hx
  intro i
  change x oneTime i = x zeroTime (π i)
  rw [hx.1, hx.2]

end SFLean.Full.W.MGX091
