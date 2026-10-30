module

public import SFLean.W.RESID201.Rows
public import SFLean.W.RESID201.NativeForm
public import SFLean.Full.Contrib.CC01.HalfTrace.IntegralAction

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID201
open SFLean.Full.Contrib SFLean.Full.Contrib.ACAL
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy

theorem nativeKernel_measurable (q : SUPT.Job) (t : Paths.Duration) :
    Measurable (fun XY : Config q.N × Config q.N => nativeKernelValue q t XY.1 XY.2) := by
  exact ((((FOX002.symmetrizedKernel_measurable q.N (SUPT.length q)
    (q.alpha / SUPT.density q) t).comp
      ((ACAL.projectConfiguration_measurable q).prodMap
        (ACAL.projectConfiguration_measurable q))).ennreal_toReal).complex_ofReal)

theorem nativeKernel_bound (q : SUPT.Job) (t : Paths.Duration) :
    ∃ C : ℝ, ∀ XY : Config q.N × Config q.N, ‖nativeKernelValue q t XY.1 XY.2‖ ≤ C := by
  obtain ⟨C, _, hb⟩ := F2OP007.torusKernel_uniform_bound q.N (SUPT.length q) t.val t.property
  refine ⟨C, fun XY => ?_⟩
  have h := hb (q.alpha / SUPT.density q) (projectConfiguration q XY.1)
    (projectConfiguration q XY.2)
  simpa only [SFLean.Full.Fix2.OP.torusKernel, dite_eq_left t.property,
    nativeKernelValue, F2OP001.boseKernelValue] using h

theorem nativeKernel_pair_integrable (q : SUPT.Job) (t : Paths.Duration)
    (f g : Scalar (energyParameters q).geometry q.N) :
    Integrable (fun XY : Config q.N × Config q.N =>
      star (g XY.1) * nativeKernelValue q t XY.1 XY.2 * f XY.2)
      ((configLaw (energyParameters q).geometry q.N).prod
        (configLaw (energyParameters q).geometry q.N)) := by
  let : IsFiniteMeasure (configLaw (energyParameters q).geometry q.N) :=
    THW018.torusConfig_finite (SUPT.length q) q.N
  obtain ⟨C, hb⟩ := nativeKernel_bound q t
  have hf : Integrable f (configLaw (energyParameters q).geometry q.N) :=
    (Lp.memLp f).integrable (by norm_num)
  have hg : Integrable g (configLaw (energyParameters q).geometry q.N) :=
    (Lp.memLp g).integrable (by norm_num)
  apply ((hg.norm.mul_prod hf.norm).const_mul C).mono'
  · exact (((continuous_star.measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul
      (nativeKernel_measurable q t)).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).aestronglyMeasurable
  · apply ae_of_all
    intro XY
    simp only [norm_mul, norm_star]
    calc
      _ ≤ ‖g XY.1‖ * C * ‖f XY.2‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb XY) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

theorem nativeKernel_pairing_heat (q : SUPT.Job)
    (hp : parametersValid (energyParameters q)) (t : Paths.Duration)
    (e : ℝ) (u : Jet (energyParameters q).geometry q.N)
    (hu : weakEigenvector (energyParameters q).geometry (radius (energyParameters q))
      q.N (fun _ => 0) e u) (he : 0 ≤ e)
    (g : Scalar (energyParameters q).geometry q.N) :
    (∫ XY : Config q.N × Config q.N,
      star (g XY.1) * nativeKernelValue q t XY.1 XY.2 * u.1 XY.2
        ∂((configLaw (energyParameters q).geometry q.N).prod
          (configLaw (energyParameters q).geometry q.N))) =
      inner ℂ g ((Real.exp (-t.val * e) : ℂ) • u.1) := by
  let L := SUPT.length q
  let r := radius (energyParameters q)
  let f' := THW003.scalarTransport q.N L u.1
  let g' := THW003.scalarTransport q.N L g
  let F : Paths.Configuration q.N L × Paths.Configuration q.N L → ℂ :=
    fun XY => star (g' XY.1) *
      ((Paths.symmetrizedKernel q.N L r t XY.1 XY.2).toReal : ℂ) * f' XY.2
  let : IsFiniteMeasure (configLaw (energyParameters q).geometry q.N) :=
    THW018.torusConfig_finite L q.N
  have hP : MeasurePreserving
      (fun XY : Config q.N × Config q.N => (projectConfiguration q XY.1,
        projectConfiguration q XY.2))
      ((configLaw (energyParameters q).geometry q.N).prod
        (configLaw (energyParameters q).geometry q.N))
      ((Paths.torusLebesgue q.N L).prod (Paths.torusLebesgue q.N L)) :=
    (ACAL02.project_preserving q).prod (ACAL02.project_preserving q)
  have hg := (Measure.quasiMeasurePreserving_fst
    (μ := configLaw (energyParameters q).geometry q.N)
    (ν := configLaw (energyParameters q).geometry q.N)).ae_eq_comp
      (scalarTransport_project q.N L g)
  have hf := (Measure.quasiMeasurePreserving_snd
    (μ := configLaw (energyParameters q).geometry q.N)
    (ν := configLaw (energyParameters q).geometry q.N)).ae_eq_comp
      (scalarTransport_project q.N L u.1)
  have hFm : Measurable F := by
    exact (((continuous_star.measurable.comp
      ((Lp.stronglyMeasurable g').measurable.comp measurable_fst)).mul
      ((FOX002.symmetrizedKernel_measurable q.N L r t).ennreal_toReal.complex_ofReal)).mul
        ((Lp.stronglyMeasurable f').measurable.comp measurable_snd))
  have hbos : OAI.HardSphere.bosonic f' :=
    (OAI.HardSphere.mem_groundFormSubmodule.mp (native_donor_ground hp.1 u hu.1)).2
  calc
    _ = ∫ XY, F (projectConfiguration q XY.1, projectConfiguration q XY.2)
        ∂((configLaw (energyParameters q).geometry q.N).prod
          (configLaw (energyParameters q).geometry q.N)) := by
      apply integral_congr_ae
      filter_upwards [hg, hf] with XY h1 h2
      change g' (projectConfiguration q XY.1) = g XY.1 at h1
      change f' (projectConfiguration q XY.2) = u.1 XY.2 at h2
      change star (g XY.1) *
        ((Paths.symmetrizedKernel q.N L r t (projectConfiguration q XY.1)
          (projectConfiguration q XY.2)).toReal : ℂ) * u.1 XY.2 =
        star (g' (projectConfiguration q XY.1)) *
          ((Paths.symmetrizedKernel q.N L r t (projectConfiguration q XY.1)
            (projectConfiguration q XY.2)).toReal : ℂ) * f' (projectConfiguration q XY.2)
      rw [h1, h2]
    _ = ∫ XY, F XY ∂((Paths.torusLebesgue q.N L).prod (Paths.torusLebesgue q.N L)) := by
      have hmap : AEStronglyMeasurable F
          (((configLaw (energyParameters q).geometry q.N).prod
            (configLaw (energyParameters q).geometry q.N)).map
              (fun XY => (projectConfiguration q XY.1, projectConfiguration q XY.2))) := by
        rw [hP.map_eq]
        exact hFm.aestronglyMeasurable
      exact (integral_map hP.measurable.aemeasurable hmap).symm.trans (by rw [hP.map_eq])
    _ = inner ℂ g' (OAI.HardSphere.formHeat q.N L r t.val f') := by
      change (∫ XY, F XY ∂((SFLean.Full.Defs.Paths.torusLebesgue q.N L).prod
        (SFLean.Full.Defs.Paths.torusLebesgue q.N L))) =
          inner ℂ g' (OAI.HardSphere.formHeat q.N L r t.val f')
      rw [← FOX002.torusLaw_eq_torusLebesgue]
      exact (F2OP007.symmetrizedKernel_pairs_formHeat q.N L r t f' g' hbos).symm
    _ = _ := by
      rw [native_donor_heat hp.1 u hu he t.val t.property]
      simpa only [LinearIsometryEquiv.map_smul] using
        ((THW003.scalarTransport q.N L).inner_map_map g
          ((Real.exp (-t.val * e) : ℂ) • u.1))

theorem nativeKernel_heat_action (q : SUPT.Job)
    (hp : parametersValid (energyParameters q)) (t : Paths.Duration)
    (e : ℝ) (u : Jet (energyParameters q).geometry q.N)
    (hu : weakEigenvector (energyParameters q).geometry (radius (energyParameters q))
      q.N (fun _ => 0) e u) (he : 0 ≤ e) :
    ∀ᵐ X ∂configLaw (energyParameters q).geometry q.N,
      (∫ Y, nativeKernelValue q t X Y * u.1 Y
        ∂configLaw (energyParameters q).geometry q.N) =
          (Real.exp (-t.val * e) : ℂ) * u.1 X := by
  let : IsFiniteMeasure (configLaw (energyParameters q).geometry q.N) :=
    THW018.torusConfig_finite (SUPT.length q) q.N
  obtain ⟨C, hC⟩ := nativeKernel_bound q t
  let k : Config q.N × Config q.N → ℂ := fun XY => nativeKernelValue q t XY.1 XY.2
  have hk : Measurable k := nativeKernel_measurable q t
  have hm := CC01.HalfTrace.bounded_kernel_action_memLp k hk C hC u.1
  have heq : hm.toLp _ = (Real.exp (-t.val * e) : ℂ) • u.1 := by
    apply ext_inner_left ℂ
    intro g
    rw [CC01.HalfTrace.bounded_kernel_action_pairing k hk C hC u.1 g
      (nativeKernel_pair_integrable q t u.1 g)]
    exact nativeKernel_pairing_heat q hp t e u hu he g
  have hval := hm.coeFn_toLp
  rw [heq] at hval
  filter_upwards [hval, Lp.coeFn_smul (Real.exp (-t.val * e) : ℂ) u.1] with X h1 h2
  exact h1.symm.trans h2

end SFLean.Full.W.RESID201
