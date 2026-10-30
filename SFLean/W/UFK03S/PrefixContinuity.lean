module

public import SFLean.W.UFK03S.WienerEndpoints
public import OAI.Analysis.HardSphere.Bridges.NormalizedPrefix

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK03S

open SFLean.Full.Contrib.BHYP
open SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def prefixPath (γ : C(Time, Euclidean ι)) (u : Time) : C(Time, Euclidean ι) :=
  γ.comp (OAI.HardSphere.Wiener.prefixTime u)

theorem prefixPath_continuous (γ : C(Time, Euclidean ι)) : Continuous (prefixPath γ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Time × Time => γ (OAI.HardSphere.Wiener.prefixTime p.1 p.2))
  apply γ.continuous.comp
  apply Continuous.subtype_mk
  change Continuous (fun p : Time × Time => p.1.val * p.2.val)
  fun_prop

theorem prefix_survival_locally_constant (G : Set (Euclidean ι)) (hG : IsOpen G)
    (γ : C(Time, Euclidean ι)) (u : Time) (hu : γ u ∈ G) :
    ∀ᶠ v in 𝓝 u,
      UFK04.pathStaysIn G (prefixPath γ v) ↔ UFK04.pathStaysIn G (prefixPath γ u) := by
  by_cases hs : UFK04.pathStaysIn G (prefixPath γ u)
  · have he := (prefixPath_continuous γ).continuousAt.preimage_mem_nhds
      ((UFK04.pathStaysIn_isOpen hG).mem_nhds hs)
    filter_upwards [he] with v hv
    exact iff_of_true hv hs
  · have hfail := hs
    obtain ⟨s, hs⟩ := not_forall.mp hs
    let q := OAI.HardSphere.Wiener.prefixTime u s
    have hqu : (q : ℝ) < u.val := by
      apply lt_of_le_of_ne (OAI.HardSphere.Wiener.prefixTime_le u s)
      intro he
      have hq : q = u := Subtype.ext he
      apply hs
      change γ q ∈ G
      rw [hq]
      exact hu
    have he : ∀ᶠ v : Time in 𝓝 u, q.val < v.val :=
      (continuous_subtype_val.tendsto u).eventually (lt_mem_nhds hqu)
    filter_upwards [he] with v hv
    apply iff_of_false ?_ hfail
    intro hstay
    have hvpos : 0 < v.val := lt_of_le_of_lt q.property.1 hv
    let r : Time := ⟨q.val / v.val, div_nonneg q.property.1 hvpos.le,
      (div_le_one hvpos).mpr hv.le⟩
    have hvr : OAI.HardSphere.Wiener.prefixTime v r = q := by
      apply Subtype.ext
      change v.val * (q.val / v.val) = q.val
      field_simp
    apply hs
    simpa only [prefixPath, ContinuousMap.comp_apply, hvr] using hstay r

theorem indicatorL2_tendsto_of_eventuallyEq {Ω A : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {l : Filter A} [l.IsCountablyGenerated]
    (S : A → Set Ω) (hS : ∀ a, MeasurableSet (S a))
    (S₀ : Set Ω) (hS₀ : MeasurableSet S₀) (f : Lp ℂ 2 μ)
    (he : ∀ᵐ x ∂μ, f x ≠ 0 → ∀ᶠ a in l, (x ∈ S a ↔ x ∈ S₀)) :
    Tendsto (fun a => FKW2.indicatorL2 μ (S a) (hS a) f) l
      (𝓝 (FKW2.indicatorL2 μ S₀ hS₀ f)) := by
  let F (a : A) (x : Ω) : ℝ := ‖(S a).indicator f x - S₀.indicator f x‖ ^ 2
  have hF (a : A) : AEStronglyMeasurable (F a) μ :=
    (((Lp.memLp f).aestronglyMeasurable.indicator (hS a)).sub
      ((Lp.memLp f).aestronglyMeasurable.indicator hS₀)).norm.pow 2
  have hbound (a : A) (x : Ω) : ‖F a x‖ ≤ ‖f x‖ ^ 2 := by
    by_cases hx : x ∈ S a <;> by_cases hx₀ : x ∈ S₀ <;> simp [F, hx, hx₀]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun a => F a x) l (𝓝 0) := by
    filter_upwards [he] with x hx
    by_cases hf : f x = 0
    · have hz : ∀ a, F a x = 0 := by
        intro a
        by_cases ha : x ∈ S a <;> by_cases h₀ : x ∈ S₀ <;> simp [F, ha, h₀, hf]
      simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : A => (0 : ℝ)) l (𝓝 0))
    · apply tendsto_const_nhds.congr'
      filter_upwards [hx hf] with a ha
      have hi : (S a).indicator f x = S₀.indicator f x := by
        by_cases h : x ∈ S₀
        · simp [h, ha.mpr h]
        · have hn : x ∉ S a := fun hh => h (ha.mp hh)
          simp [h, hn]
      simp [F, hi]
  have h := tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ ^ 2)
    (Filter.Eventually.of_forall hF)
    (Filter.Eventually.of_forall fun a => Filter.Eventually.of_forall (hbound a))
    ((Lp.memLp f).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)) hlim
  have hsq (a : A) : dist (FKW2.indicatorL2 μ (S a) (hS a) f)
      (FKW2.indicatorL2 μ S₀ hS₀ f) ^ 2 = ∫ x, F a x ∂μ := by
    rw [dist_eq_norm, OAI.IndicatorStrong.norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (FKW2.indicatorL2 μ (S a) (hS a) f)
        (FKW2.indicatorL2 μ S₀ hS₀ f),
      FKW2.indicatorL2_ae μ (S a) (hS a) f,
      FKW2.indicatorL2_ae μ S₀ hS₀ f] with x hd hi hj
    rw [hd, Pi.sub_apply, hi, hj]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [integral_zero, ← hsq, Real.sqrt_sq dist_nonneg, Real.sqrt_zero,
    Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h

def endpointAt (T : ℝ) (u : Time) (p : Sample ι) : Euclidean ι := motion T p u

theorem endpointAt_preserving (T : ℝ) (u : Time) :
    MeasurePreserving (endpointAt (ι := ι) T u) (sampleLaw ι) (euclideanLaw ι) := by
  letI := coordinateLaw_probability (ι := ι)
  letI := euclideanLaw_sFinite (ι := ι)
  letI := euclideanLaw_haar (ι := ι)
  let shift (w : Coordinates ι) := Real.sqrt (2 * T) • WithLp.toLp 2 (fun i => w i u)
  have hs := (MeasurePreserving.id (coordinateLaw ι)).skew_product
    (show Measurable (fun p : Coordinates ι × Euclidean ι => p.2 + shift p.1) by
      unfold shift
      fun_prop)
    (Filter.Eventually.of_forall fun w =>
      (measurePreserving_add_right (euclideanLaw ι) (shift w)).map_eq)
  exact measurePreserving_snd.comp (hs.comp Measure.measurePreserving_swap)

def pullAt (T : ℝ) (u : Time) : EuclideanL2 ι →ₗᵢ[ℂ] Lp ℂ 2 (sampleLaw ι) :=
  Lp.compMeasurePreservingₗᵢ ℂ (endpointAt T u) (endpointAt_preserving T u)

theorem pullAt_ae (T : ℝ) (u : Time) (g : EuclideanL2 ι) :
    pullAt T u g =ᵐ[sampleLaw ι] fun p => g (endpointAt T u p) :=
  Lp.coeFn_compMeasurePreserving g (endpointAt_preserving T u)

theorem pullAt_continuous (T : ℝ) (g : EuclideanL2 ι) :
    Continuous (fun u : Time => pullAt T u g) := by
  letI := coordinateLaw_probability (ι := ι)
  letI := euclideanLaw_haar (ι := ι)
  let : (sampleLaw ι).InnerRegularCompactLTTop :=
    MeasureTheory.instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace _
  let F (u : Time) : C(Sample ι, Euclidean ι) :=
    ⟨endpointAt T u, (continuous_eval_const u).comp (motion_continuous T)⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Time × Sample ι => motion T p.2 p.1)
    exact Continuous.eval ((motion_continuous T).comp continuous_snd) continuous_fst
  exact (continuous_const : Continuous (fun _ : Time => g)).compMeasurePreservingLp
    hF (fun u => endpointAt_preserving T u) (by norm_num)

def prefixSurvival (G : Set (Euclidean ι)) (T : ℝ) (u : Time) : Set (Sample ι) :=
  {p | UFK04.pathStaysIn G (prefixPath (motion T p) u)}

theorem prefixSurvival_measurable (G : Set (Euclidean ι)) (hG : IsOpen G)
    (T : ℝ) (u : Time) : MeasurableSet (prefixSurvival G T u) := by
  apply (UFK04.pathStaysIn_isOpen hG).measurableSet.preimage
  exact ((ContinuousMap.continuous_precomp _).comp (motion_continuous T)).measurable

def prefixMultiplier (G : Set (Euclidean ι)) (hG : IsOpen G) (T : ℝ) (u : Time) :
    Lp ℂ 2 (sampleLaw ι) →L[ℂ] Lp ℂ 2 (sampleLaw ι) :=
  FKW2.indicatorL2 _ (prefixSurvival G T u) (prefixSurvival_measurable G hG T u)

theorem prefixMultiplier_norm_le (G : Set (Euclidean ι)) (hG : IsOpen G)
    (T : ℝ) (u : Time) (f : Lp ℂ 2 (sampleLaw ι)) :
    ‖prefixMultiplier G hG T u f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [FKW2.indicatorL2_ae _ _ (prefixSurvival_measurable G hG T u) f] with p hp
  change ‖FKW2.indicatorL2 (sampleLaw ι) (prefixSurvival G T u)
    (prefixSurvival_measurable G hG T u) f p‖ ≤ ‖f p‖
  rw [hp]
  exact norm_indicator_le_norm_self _ _

theorem prefixKilledPull_continuous (G : Set (Euclidean ι)) (hG : IsOpen G)
    (T : ℝ) (g : Operators.physicalSpace (euclideanFormDomain ι G)) :
    Continuous (fun u : Time => prefixMultiplier G hG T u (pullAt T u (g : EuclideanL2 ι))) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let f := (g : EuclideanL2 ι)
  have hs : Tendsto (fun v : Time => prefixMultiplier G hG T v (pullAt T u f))
      (𝓝 u) (𝓝 (prefixMultiplier G hG T u (pullAt T u f))) := by
    apply indicatorL2_tendsto_of_eventuallyEq
      _ _ (prefixSurvival_measurable G hG T) _ (prefixSurvival_measurable G hG T u)
    have ho := (endpointAt_preserving (ι := ι) T u).quasiMeasurePreserving.ae
      (HFKA02.space_supported hG g)
    filter_upwards [pullAt_ae T u f, ho] with p hp ho
    intro hn
    have hpu : motion T p u ∈ G := by
      by_contra hc
      exact hn (hp.trans (ho hc))
    exact prefix_survival_locally_constant G hG (motion T p) u hpu
  have he : Tendsto (fun v : Time => ‖pullAt T v f - pullAt T u f‖) (𝓝 u) (𝓝 0) := by
    simpa using (((pullAt_continuous T f).tendsto u).sub_const (pullAt T u f)).norm
  have hm := (hs.sub_const (prefixMultiplier G hG T u (pullAt T u f))).norm
  simp only [sub_self, norm_zero] at hm
  change Tendsto _ _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using he.add hm)
  intro v
  calc
    _ ≤ ‖prefixMultiplier G hG T v (pullAt T v f) -
        prefixMultiplier G hG T v (pullAt T u f)‖ +
        ‖prefixMultiplier G hG T v (pullAt T u f) -
        prefixMultiplier G hG T u (pullAt T u f)‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (prefixMultiplier G hG T v (pullAt T v f))
        (prefixMultiplier G hG T v (pullAt T u f))
        (prefixMultiplier G hG T u (pullAt T u f))
    _ ≤ _ := by
      apply add_le_add ?_ le_rfl
      simpa only [map_sub] using
        prefixMultiplier_norm_le G hG T v (pullAt T v f - pullAt T u f)

end SFLean.Full.W.UFK03S
