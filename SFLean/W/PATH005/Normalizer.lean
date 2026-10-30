module

public import SFLean.W.PATH005.Geometry

@[expose] public section

/-! Positive finite normalization in Definition 3.7 (`def:id-path-measure`), P:1279. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH005
open SFLean.Full.Defs.Paths

theorem measurable_survival_integrand (N : ℕ) (β : Duration) (π : Equiv.Perm (Fin N))
    (s : Set (ContainerPath N)) (hs : MeasurableSet s) :
    Measurable (fun X : Start N => euclideanBridge N β X (fun i => X (π i)) s) := by
  have hperm : Measurable (fun X : Start N => (X, fun i => X (π i))) :=
    measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (π i))
  have hk := (measurable_euclidean_bridge N β).comp hperm
  have hresult := (Measure.measurable_coe hs).comp hk
  exact hresult

theorem container_sector_survival (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (β : Duration) (π : Equiv.Perm (Fin N))
    (hs : MeasurableSet (containerSurvives N L a Ω)) :
    containerSectorLaw N L a Ω β π {s | s.2 ∈ containerSurvives N L a Ω} =
      ∫⁻ X in containerAllowed N L a Ω,
        euclideanBridge N β X (fun i => X (π i)) (containerSurvives N L a Ω)
        ∂configurationLebesgue N := by
  have hevent : MeasurableSet {s : ContainerSample N | s.2 ∈ containerSurvives N L a Ω} :=
    measurable_snd hs
  rw [containerSectorLaw, Measure.bind_apply hevent (measurable_container_kernel N β π).aemeasurable]
  apply lintegral_congr
  intro X
  exact Measure.map_apply (measurable_const.prodMk measurable_id) hevent

theorem container_partition_eq (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (β : Duration) (hs : MeasurableSet (containerSurvives N L a Ω)) :
    containerPartition N L a Ω β = (N.factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm (Fin N), ∫⁻ X in containerAllowed N L a Ω,
        euclideanBridge N β X (fun i => X (π i)) (containerSurvives N L a Ω)
        ∂configurationLebesgue N := by
  simp only [containerPartition, rawContainerBose, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Measure.sum_apply_of_countable, tsum_fintype,
    container_sector_survival N L a Ω β _ hs]

theorem ContainerNormalizerStatement_holds :
    SFLean.Full.Defs.Paths.ContainerNormalizerStatement := by
  intro hdomain hsmall N L a Ω β _hN _ha hΩ hbΩ _hneΩ hne
  have hopen := (hdomain.2 N L a Ω hΩ).1
  have hsurv := (hdomain.2 N L a Ω hΩ).2.measurableSet
  rw [container_partition_eq N L a Ω β hsurv]
  have hvol : configurationLebesgue N (containerAllowed N L a Ω) < ⊤ :=
    container_allowed_measure_lt_top N L a Ω hbΩ
  have hbound (π : Equiv.Perm (Fin N)) :
      (∫⁻ X in containerAllowed N L a Ω,
        euclideanBridge N β X (fun i => X (π i)) (containerSurvives N L a Ω)
        ∂configurationLebesgue N) ≤
      endpointWeight N β 0 0 * configurationLebesgue N (containerAllowed N L a Ω) := by
    calc
      _ ≤ ∫⁻ _X in containerAllowed N L a Ω, endpointWeight N β 0 0
          ∂configurationLebesgue N := lintegral_mono fun X => euclidean_bridge_le N β X _ _
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hfinite (π : Equiv.Perm (Fin N)) :
      (∫⁻ X in containerAllowed N L a Ω,
        euclideanBridge N β X (fun i => X (π i)) (containerSurvives N L a Ω)
        ∂configurationLebesgue N) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (endpoint_weight_ne_top N β 0 0) hvol.ne)
      (hbound π)
  have hid : 0 < ∫⁻ X in containerAllowed N L a Ω,
      euclideanBridge N β X X (containerSurvives N L a Ω) ∂configurationLebesgue N := by
    have hmeas : Measurable (fun X : Start N =>
        euclideanBridge N β X X (containerSurvives N L a Ω)) :=
      measurable_survival_integrand N β (Equiv.refl _) _ hsurv
    apply (setLIntegral_pos_iff hmeas).2
    apply (configuration_open_pos N _ hopen hne).trans_le
    apply measure_mono
    intro X hX
    exact ⟨(self_bridge_survival_pos hdomain hsmall N L a Ω β hΩ X hX).ne', hX⟩
  have hsum : 0 < ∑ π : Equiv.Perm (Fin N), ∫⁻ X in containerAllowed N L a Ω,
      euclideanBridge N β X (fun i => X (π i)) (containerSurvives N L a Ω)
      ∂configurationLebesgue N := by
    apply hid.trans_le
    have hsingle := Finset.single_le_sum (f := fun π : Equiv.Perm (Fin N) =>
      ∫⁻ X in containerAllowed N L a Ω,
        euclideanBridge N β X (fun i => X (π i)) (containerSurvives N L a Ω)
        ∂configurationLebesgue N) (fun _ _ => bot_le)
      (Finset.mem_univ (Equiv.refl (Fin N)))
    exact hsingle
  constructor
  · exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by simp)) hsum.ne').ne'
  · apply ENNReal.mul_ne_top
    · apply ENNReal.inv_ne_top.mpr
      exact_mod_cast Nat.factorial_ne_zero N
    · exact ENNReal.sum_ne_top.mpr (fun π _ => hfinite π)

end SFLean.Full.W.PATH005
