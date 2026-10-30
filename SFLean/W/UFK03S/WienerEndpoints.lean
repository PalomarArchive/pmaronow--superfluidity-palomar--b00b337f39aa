module

public import SFLean.W.UFK04.EuclideanZeroSymmetry
public import SFLean.W.FKW2.EndpointLaw
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK03S

open SFLean.Full.Contrib.BHYP
open SFLean.Full.Defs.Paths

abbrev Coordinates (ι : Type) := ι → C(Time, ℝ)

def coordinateLaw (ι : Type) [Fintype ι] : Measure (Coordinates ι) :=
  Measure.pi (fun _ => OAI.HardSphere.Wiener.wiener)

abbrev Sample (ι : Type) := Euclidean ι × Coordinates ι

def sampleLaw (ι : Type) [Fintype ι] [DecidableEq ι] : Measure (Sample ι) :=
  (euclideanLaw ι).prod (coordinateLaw ι)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem coordinateLaw_probability : IsProbabilityMeasure (coordinateLaw ι) := by
  unfold coordinateLaw
  infer_instance

theorem euclideanLaw_haar : Measure.IsAddHaarMeasure (euclideanLaw ι) := by
  unfold euclideanLaw
  infer_instance

theorem euclideanLaw_sFinite : SFinite (euclideanLaw ι) := by
  unfold euclideanLaw
  infer_instance

def motion (t : ℝ) (p : Sample ι) : C(Time, Euclidean ι) :=
  ⟨fun s => p.1 + Real.sqrt (2 * t) • WithLp.toLp 2 (fun i => p.2 i s), by
    fun_prop⟩

def endpoint (t : ℝ) (p : Sample ι) : Euclidean ι := motion t p oneTime

def survival (G : Set (Euclidean ι)) (t : ℝ) : Set (Sample ι) :=
  {p | ∀ s, motion t p s ∈ G}

theorem motion_continuous (t : ℝ) : Continuous (motion (ι := ι) t) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Sample ι × Time =>
    p.1.1 + Real.sqrt (2 * t) • WithLp.toLp 2 (fun i => p.1.2 i p.2))
  fun_prop

theorem motion_time_continuous (p : Sample ι) : Continuous (fun t : ℝ => motion t p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : ℝ × Time =>
    p.1 + Real.sqrt (2 * q.1) • WithLp.toLp 2 (fun i => p.2 i q.2))
  fun_prop

theorem motion_zero (p : Sample ι) : motion 0 p = ContinuousMap.const Time p.1 := by
  ext s i
  simp [motion]

theorem endpoint_continuous (t : ℝ) : Continuous (endpoint (ι := ι) t) := by
  exact (continuous_eval_const oneTime).comp (motion_continuous t)

theorem endpoint_preserving (t : ℝ) :
    MeasurePreserving (endpoint (ι := ι) t) (sampleLaw ι) (euclideanLaw ι) := by
  letI := coordinateLaw_probability (ι := ι)
  letI := euclideanLaw_sFinite (ι := ι)
  letI := euclideanLaw_haar (ι := ι)
  let shift (w : Coordinates ι) := Real.sqrt (2 * t) •
    WithLp.toLp 2 (fun i => w i oneTime)
  have hs := (MeasurePreserving.id (coordinateLaw ι)).skew_product
    (show Measurable (fun p : Coordinates ι × Euclidean ι => p.2 + shift p.1) by
      unfold shift
      fun_prop)
    (Filter.Eventually.of_forall fun w =>
      (measurePreserving_add_right (euclideanLaw ι) (shift w)).map_eq)
  exact measurePreserving_snd.comp (hs.comp Measure.measurePreserving_swap)

def pullStart : EuclideanL2 ι →ₗᵢ[ℂ] Lp ℂ 2 (sampleLaw ι) := by
  letI := coordinateLaw_probability (ι := ι)
  letI := euclideanLaw_sFinite (ι := ι)
  exact Lp.compMeasurePreservingₗᵢ ℂ Prod.fst measurePreserving_fst

def pullEnd (t : ℝ) : EuclideanL2 ι →ₗᵢ[ℂ] Lp ℂ 2 (sampleLaw ι) :=
  Lp.compMeasurePreservingₗᵢ ℂ (endpoint t) (endpoint_preserving t)

theorem pullStart_ae (g : EuclideanL2 ι) :
    pullStart g =ᵐ[sampleLaw ι] fun p => g p.1 := by
  letI := coordinateLaw_probability (ι := ι)
  letI := euclideanLaw_sFinite (ι := ι)
  exact Lp.coeFn_compMeasurePreserving g measurePreserving_fst

theorem pullEnd_ae (t : ℝ) (g : EuclideanL2 ι) :
    pullEnd t g =ᵐ[sampleLaw ι] fun p => g (endpoint t p) :=
  Lp.coeFn_compMeasurePreserving g (endpoint_preserving t)

theorem pullEnd_zero (g : EuclideanL2 ι) : pullEnd 0 g = pullStart g := by
  apply Lp.ext
  filter_upwards [pullEnd_ae 0 g, pullStart_ae g] with p he hs
  rw [he, hs]
  simp [endpoint, motion_zero]

theorem pullEnd_continuous (g : EuclideanL2 ι) : Continuous (fun t : ℝ => pullEnd t g) := by
  letI := coordinateLaw_probability (ι := ι)
  letI := euclideanLaw_haar (ι := ι)
  let : (sampleLaw ι).InnerRegularCompactLTTop :=
    MeasureTheory.instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace _
  let T (t : ℝ) : C(Sample ι, Euclidean ι) := ⟨endpoint t, endpoint_continuous t⟩
  have hT : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × Sample ι =>
      p.2.1 + Real.sqrt (2 * p.1) • WithLp.toLp 2 (fun i => p.2.2 i oneTime))
    fun_prop
  exact (continuous_const : Continuous (fun _ : ℝ => g)).compMeasurePreservingLp
    hT (fun t => endpoint_preserving t) (by norm_num)

theorem survival_measurable (G : Set (Euclidean ι)) (hG : IsOpen G) (t : ℝ) :
    MeasurableSet (survival G t) := by
  exact (UFK04.pathStaysIn_isOpen hG).measurableSet.preimage (motion_continuous t).measurable

def survivalMultiplier (G : Set (Euclidean ι)) (hG : IsOpen G) (t : ℝ) :
    Lp ℂ 2 (sampleLaw ι) →L[ℂ] Lp ℂ 2 (sampleLaw ι) :=
  FKW2.indicatorL2 (sampleLaw ι) (survival G t) (survival_measurable G hG t)

theorem survivalMultiplier_ae (G : Set (Euclidean ι)) (hG : IsOpen G) (t : ℝ)
    (f : Lp ℂ 2 (sampleLaw ι)) :
    survivalMultiplier G hG t f =ᵐ[sampleLaw ι] (survival G t).indicator f :=
  FKW2.indicatorL2_ae _ _ _ f

theorem survivalMultiplier_norm_le (G : Set (Euclidean ι)) (hG : IsOpen G) (t : ℝ)
    (f : Lp ℂ 2 (sampleLaw ι)) : ‖survivalMultiplier G hG t f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [survivalMultiplier_ae G hG t f] with p hp
  rw [hp]
  exact norm_indicator_le_norm_self _ _

theorem indicatorL2_tendsto_of_eventually {Ω A : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {l : Filter A} [l.IsCountablyGenerated]
    (S : A → Set Ω) (hS : ∀ a, MeasurableSet (S a)) (f : Lp ℂ 2 μ)
    (he : ∀ᵐ x ∂μ, f x ≠ 0 → ∀ᶠ a in l, x ∈ S a) :
    Tendsto (fun a => FKW2.indicatorL2 μ (S a) (hS a) f) l (𝓝 f) := by
  let F (a : A) (x : Ω) : ℝ := ‖(S a).indicator f x - f x‖ ^ 2
  have hF (a : A) : AEStronglyMeasurable (F a) μ :=
    (((Lp.memLp f).aestronglyMeasurable.indicator (hS a)).sub
      (Lp.memLp f).aestronglyMeasurable).norm.pow 2
  have hbound (a : A) (x : Ω) : ‖F a x‖ ≤ ‖f x‖ ^ 2 := by
    by_cases hx : x ∈ S a
    · simp [F, indicator_of_mem hx]
    · simp [F, indicator_of_notMem hx]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun a => F a x) l (𝓝 0) := by
    filter_upwards [he] with x hx
    by_cases hf : f x = 0
    · have hz : ∀ a, F a x = 0 := by intro a; simp [F, hf]
      simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : A => (0 : ℝ)) l (𝓝 0))
    · apply tendsto_const_nhds.congr'
      filter_upwards [hx hf] with a ha
      simp [F, indicator_of_mem ha]
  have h := tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ ^ 2)
    (Filter.Eventually.of_forall hF)
    (Filter.Eventually.of_forall fun a => Filter.Eventually.of_forall (hbound a))
    ((Lp.memLp f).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)) hlim
  have hsq (a : A) :
      dist (FKW2.indicatorL2 μ (S a) (hS a) f) f ^ 2 = ∫ x, F a x ∂μ := by
    rw [dist_eq_norm, OAI.IndicatorStrong.norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (FKW2.indicatorL2 μ (S a) (hS a) f) f,
      FKW2.indicatorL2_ae μ (S a) (hS a) f] with x hd hi
    rw [hd, Pi.sub_apply, hi]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [integral_zero, ← hsq, Real.sqrt_sq dist_nonneg, Real.sqrt_zero,
    Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h

theorem survival_eventually {G : Set (Euclidean ι)} (hG : IsOpen G)
    (p : Sample ι) (hp : p.1 ∈ G) : ∀ᶠ t : ℝ in 𝓝 0, p ∈ survival G t := by
  change (fun t => motion t p) ⁻¹' {γ | UFK04.pathStaysIn G γ} ∈ 𝓝 0
  apply (motion_time_continuous p).continuousAt.preimage_mem_nhds
  apply (UFK04.pathStaysIn_isOpen hG).mem_nhds
  simpa only [motion_zero, UFK04.pathStaysIn, Set.mem_setOf_eq, ContinuousMap.const_apply] using
    (fun _ : Time => hp)

theorem survivalMultiplier_start_tendsto (G : Set (Euclidean ι)) (hG : IsOpen G)
    (g : Operators.physicalSpace (euclideanFormDomain ι G)) :
    Tendsto (fun t : ℝ => survivalMultiplier G hG t (pullStart (g : EuclideanL2 ι)))
      (𝓝 0) (𝓝 (pullStart (g : EuclideanL2 ι))) := by
  letI := coordinateLaw_probability (ι := ι)
  letI := euclideanLaw_sFinite (ι := ι)
  apply indicatorL2_tendsto_of_eventually _ _ (survival_measurable G hG)
  have hs := (measurePreserving_fst (μ := euclideanLaw ι) (ν := coordinateLaw ι)).quasiMeasurePreserving.ae
    (HFKA02.space_supported hG g)
  filter_upwards [hs, pullStart_ae (g : EuclideanL2 ι)] with p hp he
  intro hn
  apply survival_eventually hG
  by_contra hc
  exact hn (he.trans (hp hc))

set_option maxHeartbeats 800000 in
theorem killedPull_tendsto_zero (G : Set (Euclidean ι)) (hG : IsOpen G)
    (g : Operators.physicalSpace (euclideanFormDomain ι G)) :
    Tendsto (fun t : ℝ => survivalMultiplier G hG t (pullEnd t (g : EuclideanL2 ι)))
      (𝓝 0) (𝓝 (pullStart (g : EuclideanL2 ι))) := by
  let f := (g : EuclideanL2 ι)
  have he : Tendsto (fun t : ℝ => ‖pullEnd t f - pullStart f‖) (𝓝 0) (𝓝 0) := by
    simpa only [pullEnd_zero, sub_self, norm_zero] using
      (((pullEnd_continuous f).tendsto 0).sub_const (pullStart f)).norm
  have hs : Tendsto (fun t : ℝ =>
      ‖survivalMultiplier G hG t (pullStart f) - pullStart f‖) (𝓝 0) (𝓝 0) := by
    simpa only [f, sub_self, norm_zero] using
      ((survivalMultiplier_start_tendsto G hG g).sub_const (pullStart f)).norm
  have hbound (t : ℝ) :
      ‖survivalMultiplier G hG t (pullEnd t f) - pullStart f‖ ≤
        ‖pullEnd t f - pullStart f‖ +
          ‖survivalMultiplier G hG t (pullStart f) - pullStart f‖ := by
    calc
      _ ≤ ‖survivalMultiplier G hG t (pullEnd t f) -
          survivalMultiplier G hG t (pullStart f)‖ +
          ‖survivalMultiplier G hG t (pullStart f) - pullStart f‖ := by
            simpa only [dist_eq_norm] using
              dist_triangle (survivalMultiplier G hG t (pullEnd t f))
                (survivalMultiplier G hG t (pullStart f)) (pullStart f)
      _ ≤ _ := by
        apply add_le_add ?_ le_rfl
        simpa only [map_sub] using
          survivalMultiplier_norm_le G hG t (pullEnd t f - pullStart f)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hbound (by simpa using he.add hs)

end SFLean.Full.W.UFK03S
