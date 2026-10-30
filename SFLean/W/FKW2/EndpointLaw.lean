module

public import SFLean.W.FKP.EndpointDefect
public import SFLean.W.CC01.CFK.NiceZero

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.FKW2

open SFLean.Full.W.CC01.CFK

abbrev Sample (N : ℕ) := Ambient N × OAI.HardSphere.CoordinatePaths N

def sampleLaw (N : ℕ) : Measure (Sample N) :=
  (ambientLaw N).prod (OAI.HardSphere.coordinateWiener N)

abbrev SampleL2 (N : ℕ) := Lp ℂ 2 (sampleLaw N)

def endpoint (N : ℕ) (t : ℝ) (p : Sample N) : Ambient N :=
  p.1 + Real.sqrt (2 * t) • endpointNoise N p.2

theorem endpoint_continuous (N : ℕ) (t : ℝ) : Continuous (endpoint N t) := by
  unfold endpoint endpointNoise
  fun_prop

theorem endpoint_preserving (N : ℕ) (t : ℝ) :
    MeasurePreserving (endpoint N t) (sampleLaw N) (ambientLaw N) := by
  let : SFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
  have hs := (MeasurePreserving.id (OAI.HardSphere.coordinateWiener N)).skew_product
    (show Measurable (fun p : OAI.HardSphere.CoordinatePaths N × Ambient N =>
      p.2 + Real.sqrt (2 * t) • endpointNoise N p.1) from by
        apply Continuous.measurable
        unfold endpointNoise
        fun_prop)
    (Eventually.of_forall fun w =>
      (measurePreserving_add_right (ambientLaw N)
        (Real.sqrt (2 * t) • endpointNoise N w)).map_eq)
  exact measurePreserving_snd.comp (hs.comp (Measure.measurePreserving_swap))

def pullStart (N : ℕ) : ContainerL2 N →ₗᵢ[ℂ] SampleL2 N :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.fst measurePreserving_fst

def pullEnd (N : ℕ) (t : ℝ) : ContainerL2 N →ₗᵢ[ℂ] SampleL2 N :=
  Lp.compMeasurePreservingₗᵢ ℂ (endpoint N t) (endpoint_preserving N t)

theorem pullStart_ae (N : ℕ) (f : ContainerL2 N) :
    pullStart N f =ᵐ[sampleLaw N] fun p => f p.1 :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_fst

theorem pullEnd_ae (N : ℕ) (t : ℝ) (f : ContainerL2 N) :
    pullEnd N t f =ᵐ[sampleLaw N] fun p => f (endpoint N t p) :=
  Lp.coeFn_compMeasurePreserving f (endpoint_preserving N t)

def survival (N : ℕ) (U : Set R3) (a t : ℝ) : Set (Sample N) :=
  {p | motion N t (Fix2.OP.configurationStart p.1) p.2 ∈
    Paths.containerSurvives N Fix2.OP.unitLength a U}

theorem survival_measurable (N : ℕ) (U : Set R3) (a t : ℝ) (hU : IsOpen U) :
    MeasurableSet (survival N U a t) := by
  apply MeasurableSet.preimage
    (PATH013.DomainMeasurableStatement_holds.2 N Fix2.OP.unitLength a U hU).2.measurableSet
  exact ((motion_continuous N t).comp
    ((F2OP008.continuous_configurationStart N).comp continuous_fst |>.prodMk
      continuous_snd)).measurable

def indicatorL2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set Ω) (hS : MeasurableSet S) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).indicator hS).toLp (S.indicator f)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).indicator hS).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).indicator hS).toLp (S.indicator f))
            (((Lp.memLp g).indicator hS).toLp (S.indicator g)),
          ((Lp.memLp f).indicator hS).coeFn_toLp,
          ((Lp.memLp g).indicator hS).coeFn_toLp] with x hfg hadd hout hf hg
        rw [hfg, hout, Pi.add_apply, hf, hg]
        by_cases hx : x ∈ S
        · simp only [indicator_of_mem hx]
          exact hadd
        · simp only [indicator_of_notMem hx, add_zero]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).indicator hS).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).indicator hS).toLp (S.indicator f)),
          ((Lp.memLp f).indicator hS).coeFn_toLp] with x hcf hsm hout hf
        change (((Lp.memLp (c • f)).indicator hS).toLp (S.indicator (c • f))) x =
          (c • ((Lp.memLp f).indicator hS).toLp (S.indicator f)) x
        rw [hcf, hout, Pi.smul_apply, hf]
        by_cases hx : x ∈ S
        · simp only [indicator_of_mem hx]
          exact hsm
        · simp only [indicator_of_notMem hx, smul_zero] }
    1 (fun f => by
      simp only [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [((Lp.memLp f).indicator hS).coeFn_toLp] with x hx
      change ‖(((Lp.memLp f).indicator hS).toLp (S.indicator f)) x‖ ≤ ‖f x‖
      rw [hx]
      exact norm_indicator_le_norm_self _ _)

theorem indicatorL2_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set Ω) (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    indicatorL2 μ S hS f =ᵐ[μ] S.indicator f :=
  ((Lp.memLp f).indicator hS).coeFn_toLp

def survivalMultiplier (N : ℕ) (U : Set R3) (a t : ℝ) (hU : IsOpen U) :
    SampleL2 N →L[ℂ] SampleL2 N :=
  indicatorL2 (sampleLaw N) (survival N U a t) (survival_measurable N U a t hU)

theorem survival_reflection (N : ℕ) (U : Set R3) (a t : ℝ) (hU : IsOpen U)
    (f : SampleL2 N) : ‖(2 : ℂ) • survivalMultiplier N U a t hU f - f‖ ≤ ‖f‖ :=
  SFLean.Full.W.FKP.indicator_reflection_norm_le _ _
    (survival_measurable N U a t hU) f

end SFLean.Full.W.FKW2
