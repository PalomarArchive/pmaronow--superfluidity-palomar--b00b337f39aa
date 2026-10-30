module

public import SFLean.W.AMM29.Relabel
public import SFLean.W.AMM.Field
public import SFLean.W.LTX021.KernelTools

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal
namespace SFLean.Full.W.AMM29
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Time Start)

theorem measurable_timePotential (N : ℕ) (W : R3 → ℝ) (hW : Measurable W)
    (hbound : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    Measurable (fun w : Fin N → Path 1 =>
      timePotential W (SFLean.Full.W.F2SAN005.assemblePaths N w)) := by
  let : IsProbabilityMeasure timeLaw := SFLean.Full.W.AMM.timeLaw_probability
  have hm : Measurable (fun p : (Fin N → Path 1) × ℝ =>
      ∑ i, W (p.1 i (clampTime p.2) 0)) := by
    apply Finset.measurable_sum
    intro i _
    apply hW.comp
    exact (show Continuous (fun p : (Fin N → Path 1) × ℝ =>
      p.1 i (clampTime p.2) 0) by unfold clampTime; fun_prop).measurable
  have hi (w : Fin N → Path 1) :
      Integrable (fun u : ℝ => ∑ i, W (w i (clampTime u) 0)) timeLaw := by
    have hmeas := hm.comp
      (show Measurable (fun u : ℝ => (w, u)) from measurable_const.prodMk measurable_id)
    apply Integrable.of_bound hmeas.aestronglyMeasurable (N : ℝ)
    apply Filter.Eventually.of_forall
    intro u
    change ‖∑ i, W (w i (clampTime u) 0)‖ ≤ (N : ℝ)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => (hbound _).1))]
    calc
      _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hbound _).2)
      _ = (N : ℝ) := by simp
  have he (w : Fin N → Path 1) :
      timePotential W (SFLean.Full.W.F2SAN005.assemblePaths N w) =
        ∫ u, ∑ i, W (w i (clampTime u) 0) ∂timeLaw := by
    unfold timePotential
    split_ifs with h
    · rfl
    · exact False.elim (h (hi w))
  simp_rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_mixedFieldKernel (a : Application) (ha : a.Valid)
    (W : R3 → ℝ) (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar+1)) :
    Measurable (fun p : Start a.q.N × Start a.q.N => mixedFieldKernel a W u σ p.1 p.2) := by
  let μ (p : Start a.q.N × Start a.q.N) (i : Fin a.q.N) :=
    freeBridge (SFLean.Full.Contrib.SUPT.native a.q).geometry 1
      (kineticCoefficient 3 σ i*u) (fun _ => p.1 i) (fun _ => p.2 i)
  have hμi (i : Fin a.q.N) : Measurable (fun p => μ p i) := by
    have hmap : Measurable (fun p : Start a.q.N × Start a.q.N =>
        ((fun _ : Fin 1 => p.1 i), (fun _ : Fin 1 => p.2 i))) := by fun_prop
    have hb := (SFLean.Full.W.F2SAN006.measurable_freeBridge
      (SFLean.Full.Contrib.SUPT.native a.q).geometry 1 (kineticCoefficient 3 σ i*u)).comp hmap
    exact hb
  have hμ : Measurable (fun p => Measure.pi (μ p)) :=
    SFLean.Full.W.LTX021.measurable_pi_finite μ
      hμi
      (fun p i => ⟨lt_top_iff_ne_top.mpr
        (SFLean.Full.W.F2SAN009.freeBridge_mass_ne_top _ _ _ _ _)⟩)
  have hs := SFLean.Full.W.F2SAN005.measurable_colorSurvival a.pathJob ha.2.2 σ
  have hf := ((measurable_timePotential a.q.N W hW.1 hW.2.1).const_mul u).exp.ennreal_ofReal
  have hg := (Measure.measurable_lintegral (hf.indicator hs)).comp hμ
  have he (p : Start a.q.N × Start a.q.N) : mixedFieldKernel a W u σ p.1 p.2 =
      ENNReal.ofReal (Real.exp (-u*sectorGap a.pathJob.geometry σ)) *
        ∫⁻ w, ({w : Fin a.q.N → Path 1 | ∀ v : Time,
          (fun i => canonical (SFLean.Full.Contrib.SUPT.native a.q).geometry (w i v 0)) ∈
            @colorAllowed R3 _ a.q.N (a.nstar+1) a.pathJob.geometry σ}).indicator
          (fun w => ENNReal.ofReal (Real.exp
            (u*timePotential W (SFLean.Full.W.F2SAN005.assemblePaths a.q.N w)))) w
          ∂Measure.pi (μ p) := by
    exact congrArg (fun t => ENNReal.ofReal
      (Real.exp (-u*sectorGap a.pathJob.geometry σ))*t) (lintegral_indicator hs _).symm
  simp_rw [he]
  exact hg.const_mul _

theorem measurable_assignmentIntegrand (a : Application) (ha : a.Valid)
    (W : R3 → ℝ) (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (σ : Assignment a.q.N (a.nstar+1)) :
    Measurable (assignmentIntegrand a W σ) := by
  unfold assignmentIntegrand
  apply Finset.measurable_sum
  intro π _
  split_ifs
  · have hmap : Measurable (fun X : Start a.q.N => (X, fun i => X (π i))) := by fun_prop
    have hm := (measurable_mixedFieldKernel a ha W hW
      (beta (SFLean.Full.Contrib.SUPT.native a.q)) σ).comp hmap
    exact hm
  · exact measurable_const

theorem coloredLoop_eq_sum (a : Application) (ha : a.Valid)
    (W : R3 → ℝ) (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W) :
    coloredLoop a W = (a.q.N.factorial : ℝ≥0∞)⁻¹ * ∑ σ, assignmentLoop a W σ := by
  unfold coloredLoop
  have he (X : Start a.q.N) :
      (∑ π : Equiv.Perm (Fin a.q.N), ∑ σ : Assignment a.q.N (a.nstar+1),
        if (∀ i, σ (π i) = σ i) then
          mixedFieldKernel a W (beta (SFLean.Full.Contrib.SUPT.native a.q)) σ X (fun i => X (π i))
        else 0) = ∑ σ, assignmentIntegrand a W σ X := Finset.sum_comm
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun σ _ => measurable_assignmentIntegrand a ha W hW σ)]
  rfl

end SFLean.Full.W.AMM29
