module

public import SFLean.W.UFK08O.Representation

@[expose] public section

/-! Product-law form of the Gaussian-endpoint representation.

The sample space carries the named periodic law, the standard Gaussian endpoint law and the
Gaussian-series bridge family.  The literal mass, as a density on the product of periodic laws,
is the pushforward of the survival-weighted sample law under the endpoint map. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK08O

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

attribute [local irreducible] periodicMass

/-- Start, Gaussian endpoint coordinate and bridge family. -/
abbrev Sample (ι : Type) (L : Operators.Length) :=
  Periodic ι L × ((ι → ℝ) × BridgeFamily ι)

def sampleLaw (ι : Type) [Fintype ι] (L : Operators.Length) : Measure (Sample ι L) :=
  (periodicLaw ι L).prod ((stdGauss ι).prod (bridgeFamilyLaw ι))

theorem sampleLaw_finite (ι : Type) [Fintype ι] (L : Operators.Length) :
    IsFiniteMeasure (sampleLaw ι L) := by
  letI := HFKA06.periodicLaw_finite ι L
  letI := stdGauss_probability ι
  letI := bridgeFamily_probability ι
  unfold sampleLaw
  infer_instance

/-- Survival of the lifted bridge path in the cover of `G`, for every real time. -/
def weight (κ : ι → ℝ) (G : Set (Periodic ι L)) (t : ℝ) (ω : Sample ι L) : ℝ≥0∞ :=
  survival (coverDomain L G) (liftPath κ t (periodicRepresentative ι L ω.1) ω.2.1 ω.2.2)

/-- Start and projected Gaussian endpoint. -/
def endpoint (κ : ι → ℝ) (t : ℝ) (ω : Sample ι L) : Periodic ι L × Periodic ι L :=
  (ω.1, periodicProject ι L (shiftPoint κ t (periodicRepresentative ι L ω.1) ω.2.1))

theorem measurable_weight (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G) (t : ℝ) :
    Measurable (weight κ G t) :=
  (measurable_survival _ (coverDomain_open hG)).comp
    ((continuous_liftPath κ t).measurable.comp
      (((HFKA06.measurable_periodicRepresentative ι L).comp measurable_fst).prodMk
        measurable_snd))

theorem measurable_endpoint (κ : ι → ℝ) (t : ℝ) :
    Measurable (endpoint (L := L) κ t) :=
  measurable_fst.prodMk (measurable_project.comp
    ((continuous_shiftPoint κ t).measurable.comp
      (((HFKA06.measurable_periodicRepresentative ι L).comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))))

theorem weight_lt_top (κ : ι → ℝ) (G : Set (Periodic ι L)) (t : ℝ) (ω : Sample ι L) :
    weight κ G t ω < ⊤ := by
  unfold weight survival
  split_ifs <;> simp

theorem weight_toReal_le (κ : ι → ℝ) (G : Set (Periodic ι L)) (t : ℝ) (ω : Sample ι L) :
    (weight κ G t ω).toReal ≤ 1 := by
  unfold weight survival
  split_ifs <;> simp

theorem lintegral_mass_prod (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (t : Duration) (F : Periodic ι L × Periodic ι L → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ p, periodicMass ι L κ G (fun _ => 0) t p.1 p.2 * F p
        ∂((periodicLaw ι L).prod (periodicLaw ι L)) =
      ∫⁻ ω, weight κ G t.val ω * F (endpoint κ t.val ω) ∂sampleLaw ι L := by
  letI := HFKA06.periodicLaw_finite ι L
  letI := stdGauss_probability ι
  letI := bridgeFamily_probability ι
  have hl : Measurable (fun p : Periodic ι L × Periodic ι L =>
      periodicMass ι L κ G (fun _ => 0) t p.1 p.2 * F p) :=
    (HFKA06.measurable_periodicMass_zero ι L κ G hG t).mul hF
  have hr : Measurable (fun ω : Sample ι L => weight κ G t.val ω * F (endpoint κ t.val ω)) :=
    (measurable_weight κ G hG t.val).mul (hF.comp (measurable_endpoint κ t.val))
  rw [lintegral_prod _ hl.aemeasurable]
  unfold sampleLaw
  rw [lintegral_prod _ hr.aemeasurable]
  apply lintegral_congr
  intro x
  exact lintegral_mass κ hκ G hG t x (fun y => F (x, y))
    (hF.comp (measurable_const.prodMk measurable_id))

theorem mass_measure_eq (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (t : Duration) :
    ((periodicLaw ι L).prod (periodicLaw ι L)).withDensity
        (fun p => periodicMass ι L κ G (fun _ => 0) t p.1 p.2) =
      ((sampleLaw ι L).withDensity (weight κ G t.val)).map (endpoint κ t.val) := by
  ext s hs
  have he := measurable_endpoint (L := L) κ t.val
  rw [withDensity_apply _ hs, Measure.map_apply he hs, withDensity_apply _ (he hs)]
  have h := lintegral_mass_prod κ hκ G hG t (s.indicator 1) (measurable_one.indicator hs)
  calc ∫⁻ p in s, periodicMass ι L κ G (fun _ => 0) t p.1 p.2
        ∂((periodicLaw ι L).prod (periodicLaw ι L))
      = ∫⁻ p, periodicMass ι L κ G (fun _ => 0) t p.1 p.2 * s.indicator 1 p
          ∂((periodicLaw ι L).prod (periodicLaw ι L)) := by
        rw [← lintegral_indicator hs]
        apply lintegral_congr
        intro p
        by_cases hp : p ∈ s <;> simp [hp]
    _ = ∫⁻ ω, weight κ G t.val ω * s.indicator 1 (endpoint κ t.val ω) ∂sampleLaw ι L := h
    _ = ∫⁻ ω in endpoint κ t.val ⁻¹' s, weight κ G t.val ω ∂sampleLaw ι L := by
        rw [← lintegral_indicator (he hs)]
        apply lintegral_congr
        intro ω
        by_cases hω : endpoint κ t.val ω ∈ s
        · simp [hω, indicator_of_mem (show ω ∈ endpoint κ t.val ⁻¹' s from hω)]
        · simp [hω, indicator_of_notMem (show ω ∉ endpoint κ t.val ⁻¹' s from hω)]

/-- Bochner form: the literal kernel integral is the survival-weighted sample integral. -/
theorem integral_kernel_eq (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (t : Duration) (Φ : Periodic ι L × Periodic ι L → ℂ)
    (hΦ : Measurable Φ) :
    ∫ p, periodicKernel ι L κ G (fun _ => 0) t p.1 p.2 * Φ p
        ∂((periodicLaw ι L).prod (periodicLaw ι L)) =
      ∫ ω, ((weight κ G t.val ω).toReal : ℂ) * Φ (endpoint κ t.val ω) ∂sampleLaw ι L := by
  have hm := HFKA06.measurable_periodicMass_zero ι L κ G hG t
  have hfin : ∀ᵐ p ∂((periodicLaw ι L).prod (periodicLaw ι L)),
      periodicMass ι L κ G (fun _ => 0) t p.1 p.2 < ⊤ :=
    ae_of_all _ fun p => lt_top_iff_ne_top.mpr
      (SFLean.Full.W.HFKA.PeriodicMassFinitenessStatement_holds ι L κ hκ G hG
        (fun _ => 0) measurable_const 0 le_rfl (by intro _; simp) t p.1 p.2)
  calc ∫ p, periodicKernel ι L κ G (fun _ => 0) t p.1 p.2 * Φ p
        ∂((periodicLaw ι L).prod (periodicLaw ι L))
      = ∫ p, (periodicMass ι L κ G (fun _ => 0) t p.1 p.2).toReal • Φ p
          ∂((periodicLaw ι L).prod (periodicLaw ι L)) := by
        apply integral_congr_ae
        filter_upwards with p
        rw [HFKA06.periodicKernel_zero_eq ι L κ hκ G hG, Complex.real_smul]
    _ = ∫ p, Φ p ∂(((periodicLaw ι L).prod (periodicLaw ι L)).withDensity
          (fun p => periodicMass ι L κ G (fun _ => 0) t p.1 p.2)) :=
        (integral_withDensity_eq_integral_toReal_smul hm hfin Φ).symm
    _ = ∫ p, Φ p ∂(((sampleLaw ι L).withDensity (weight κ G t.val)).map
          (endpoint κ t.val)) := by
        rw [mass_measure_eq κ hκ G hG t]
    _ = ∫ ω, Φ (endpoint κ t.val ω) ∂((sampleLaw ι L).withDensity (weight κ G t.val)) :=
        integral_map (measurable_endpoint κ t.val).aemeasurable hΦ.aestronglyMeasurable
    _ = ∫ ω, (weight κ G t.val ω).toReal • Φ (endpoint κ t.val ω) ∂sampleLaw ι L :=
        integral_withDensity_eq_integral_toReal_smul (measurable_weight κ G hG t.val)
          (ae_of_all _ (weight_lt_top κ G t.val)) _
    _ = _ := by
        apply integral_congr_ae
        filter_upwards with ω
        rw [Complex.real_smul]

end SFLean.Full.W.UFK08O
