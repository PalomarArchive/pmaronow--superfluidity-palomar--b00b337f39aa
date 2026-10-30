module

public import SFLean.W.UFK16O.Smoothing
public import SFLean.W.UFK02S.BridgeSurvival

@[expose] public section

/-! The killed bridge with one inserted potential value, at unit rates. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK16O

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths
open SFLean.Full.W.UFK02S
open SFLean.Full.W.PATH018 (cutTime cutTime_val)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Gaussian-weighted killed bridge average of the potential at one normalized time. -/
def insMass (κ : ι → ℝ) (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ) (τ : Duration)
    (u : Time) (x y : Euclidean ι) : ℝ :=
  gaussianDensity ι κ τ x y * ∫ ω, pathWeight G (fun _ => 0) τ (bridgePoint ι κ τ x y ω) *
    V (bridgePoint ι κ τ x y ω u) ∂bridgeNoiseLaw ι

theorem measurable_insIntegrand (κ : ι → ℝ) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (τ : Duration) (u : Time) (x y : Euclidean ι) :
    Measurable (fun ω => pathWeight G (fun _ => 0) τ (bridgePoint ι κ τ x y ω) *
      V (bridgePoint ι κ τ x y ω u)) := by
  have hp := HFKA.measurable_euclideanBridgePath ι κ τ x y
  have hw := (HFKA.measurable_pathWeight G hG (fun _ => 0) measurable_const 0 (by simp) τ).comp hp
  have he := hV.comp ((continuous_eval_const u).measurable.comp hp)
  exact hw.mul he

theorem insIntegrand_integrable (κ : ι → ℝ) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (C : ℝ) (hC : ∀ z, |V z| ≤ C)
    (τ : Duration) (u : Time) (x y : Euclidean ι) :
    Integrable (fun ω => pathWeight G (fun _ => 0) τ (bridgePoint ι κ τ x y ω) *
      V (bridgePoint ι κ τ x y ω u)) (bridgeNoiseLaw ι) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := noiseLaw_probability
  apply (integrable_const C).mono' (measurable_insIntegrand κ hG V hV τ u x y).aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs, abs_mul, HFKA.pathWeight_zero]
  split
  · simpa using hC _
  · simpa using (abs_nonneg _).trans (hC 0)

/-- The insertion split of the unit-rate killed bridge, in lintegral form. -/
theorem split_lintegral_one (G : Set (Euclidean ι)) (hG : IsOpen G)
    (W : Euclidean ι → ℝ≥0∞) (hW : Measurable W) (β γ : Duration) (X Z : Euclidean ι) :
    ∫⁻ p, (survival G).indicator (fun p : C(Time, Euclidean ι) => W (p (cutTime β γ))) p
        ∂euclideanBridge ι (addDuration β γ) X Z =
      ∫⁻ Y, W Y * (euclideanBridge ι β X Y (survival G) *
        euclideanBridge ι γ Y Z (survival G)) ∂euclideanLaw ι := by
  let B := survival G
  have hB : MeasurableSet B := measurableSet_survival hG
  let E : Set (SplitSpace ι) := univ ×ˢ (B ×ˢ B)
  have hE : MeasurableSet E := MeasurableSet.univ.prod (hB.prod hB)
  let F : SplitSpace ι → ℝ≥0∞ := E.indicator (fun q => W q.1)
  have hF : Measurable F := (hW.comp measurable_fst).indicator hE
  have hcomp : (fun p => F (splitEuclidean ι β γ p)) =
      B.indicator (fun p : C(Time, Euclidean ι) => W (p (cutTime β γ))) := by
    funext p
    have hiff := survival_split_iff ι G β γ p
    by_cases hp : p ∈ B
    · have hq : splitEuclidean ι β γ p ∈ E := ⟨mem_univ _, hiff.1 hp⟩
      simp only [F, indicator_of_mem hq, indicator_of_mem hp]
      rfl
    · have hq : splitEuclidean ι β γ p ∉ E := fun h => hp (hiff.2 h.2)
      simp only [F, indicator_of_notMem hq, indicator_of_notMem hp]
  have hleft : Measurable (fun Y => euclideanBridge ι β X Y) :=
    (measurable_euclideanBridge ι β).of_uncurry_left
  have hright : Measurable (fun Y => euclideanBridge ι γ Y Z) :=
    (measurable_euclideanBridge ι γ).of_uncurry_right
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge ι β X Y) :=
    fun Y => euclideanBridge_finite ι β X Y
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge ι γ Y Z) :=
    fun Y => euclideanBridge_finite ι γ Y Z
  have hprod := SFLean.Full.W.PATH012.measurable_family_prod hleft hright
    (fun Y => euclideanBridge_finite ι β X Y)
    (fun Y => euclideanBridge_finite ι γ Y Z)
  have hatt := SFLean.Full.W.PATH012.measurable_family_attach hprod (fun _ => inferInstance)
  rw [← hcomp, ← lintegral_map hF (continuous_splitEuclidean ι β γ).measurable,
    euclidean_split ι β γ X Z]
  change ∫⁻ q, F q ∂((euclideanLaw ι).bind (fun Y =>
      ((euclideanBridge ι β X Y).prod (euclideanBridge ι γ Y Z)).map (Prod.mk Y))) = _
  rw [Measure.lintegral_bind hatt.aemeasurable hF.aemeasurable]
  apply lintegral_congr
  intro Y
  rw [lintegral_map hF measurable_prodMk_left]
  have hY : (fun q => F (Y, q)) = (B ×ˢ B).indicator (fun _ => W Y) := by
    funext q
    by_cases hq : q ∈ B ×ˢ B
    · have hq' : (Y, q) ∈ E := ⟨mem_univ _, hq⟩
      simp only [F, indicator_of_mem hq', indicator_of_mem hq]
    · have hq' : (Y, q) ∉ E := fun h => hq h.2
      simp only [F, indicator_of_notMem hq', indicator_of_notMem hq]
  rw [hY, lintegral_indicator_const (hB.prod hB), Measure.prod_prod]

theorem zk_one_re (G : Set (Euclidean ι)) (hG : IsOpen G) (β : Duration) (X Y : Euclidean ι) :
    (zk (fun _ => 1) G β X Y).re = ((euclideanBridge ι β X Y) (survival G)).toReal := by
  have h := zeroKernel_eq_mass ι G hG β X Y
  change zk (fun _ => 1) G β X Y = _ at h
  rw [h, Complex.ofReal_re]

/-- Nonnegative bounded insertion, unit rates. -/
theorem split_nonneg_one (G : Set (Euclidean ι)) (hG : IsOpen G)
    (W : Euclidean ι → ℝ) (hW : Measurable W) (C : ℝ) (hW0 : ∀ z, 0 ≤ W z)
    (hWC : ∀ z, W z ≤ C) (β γ : Duration) (X Z : Euclidean ι) :
    Integrable (fun Y => (zk (fun _ => 1) G β X Y).re * W Y * (zk (fun _ => 1) G γ Y Z).re)
      (euclideanLaw ι) ∧
    insMass (fun _ => 1) G W (addDuration β γ) (cutTime β γ) X Z =
      ∫ Y, (zk (fun _ => 1) G β X Y).re * W Y * (zk (fun _ => 1) G γ Y Z).re
        ∂euclideanLaw ι := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := noiseLaw_probability
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge ι β X Y) :=
    fun Y => euclideanBridge_finite ι β X Y
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge ι γ Y Z) :=
    fun Y => euclideanBridge_finite ι γ Y Z
  let B := survival G
  have hB : MeasurableSet B := measurableSet_survival hG
  have hWm : Measurable (fun z => ENNReal.ofReal (W z)) := hW.ennreal_ofReal
  have hlin := split_lintegral_one G hG (fun z => ENNReal.ofReal (W z)) hWm β γ X Z
  let F : Euclidean ι → ℝ≥0∞ := fun Y => ENNReal.ofReal (W Y) *
    (euclideanBridge ι β X Y B * euclideanBridge ι γ Y Z B)
  have hFm : Measurable F :=
    hWm.mul (((Measure.measurable_coe hB).comp (measurable_euclideanBridge ι β).of_uncurry_left).mul
      ((Measure.measurable_coe hB).comp (measurable_euclideanBridge ι γ).of_uncurry_right))
  letI : IsFiniteMeasure (euclideanBridge ι (addDuration β γ) X Z) :=
    euclideanBridge_finite ι (addDuration β γ) X Z
  have hfin : ∫⁻ Y, F Y ∂euclideanLaw ι ≠ ⊤ := by
    change ∫⁻ Y, ENNReal.ofReal (W Y) * (euclideanBridge ι β X Y (survival G) *
        euclideanBridge ι γ Y Z (survival G)) ∂euclideanLaw ι ≠ ⊤
    rw [← hlin]
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _p, ENNReal.ofReal C ∂euclideanBridge ι (addDuration β γ) X Z := by
        apply lintegral_mono
        intro p
        by_cases hp : p ∈ survival G
        · rw [indicator_of_mem hp]
          exact ENNReal.ofReal_le_ofReal (hWC _)
        · rw [indicator_of_notMem hp]
          exact zero_le
      _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hrhs : (fun Y => (zk (fun _ => 1) G β X Y).re * W Y * (zk (fun _ => 1) G γ Y Z).re) =
      fun Y => (F Y).toReal := by
    funext Y
    simp only [F, zk_one_re G hG, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hW0 Y)]
    ring
  refine ⟨?_, ?_⟩
  · rw [hrhs]
    exact integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hfin
  rw [hrhs, integral_toReal hFm.aemeasurable (Eventually.of_forall fun Y =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)))]
  change _ = (∫⁻ Y, ENNReal.ofReal (W Y) * (euclideanBridge ι β X Y (survival G) *
        euclideanBridge ι γ Y Z (survival G)) ∂euclideanLaw ι).toReal
  rw [← hlin]
  -- the left side as a bridge-law integral
  let P := HFKA.euclideanBridgePath ι (fun _ => 1) (addDuration β γ) X Z
  have hP : Measurable P := HFKA.measurable_euclideanBridgePath ι (fun _ => 1) _ X Z
  have hI : Measurable ((survival G).indicator
      (fun p : C(Time, Euclidean ι) => ENNReal.ofReal (W (p (cutTime β γ))))) :=
    (hWm.comp (continuous_eval_const _).measurable).indicator hB
  rw [UFK02S.euclideanBridge, normalizedBridge_noise, lintegral_smul_measure,
    lintegral_map hI hP, smul_eq_mul, ENNReal.toReal_mul, UFK02S.endpointWeight,
    ENNReal.toReal_ofReal (HFKA03.zero_gaussian_nonneg _ X Z)]
  unfold insMass
  congr 1
  have hnn : 0 ≤ᵐ[bridgeNoiseLaw ι] fun ω =>
      pathWeight G (fun _ => 0) (addDuration β γ)
        (bridgePoint ι (fun _ => 1) (addDuration β γ) X Z ω) *
      W (bridgePoint ι (fun _ => 1) (addDuration β γ) X Z ω (cutTime β γ)) :=
    Eventually.of_forall fun ω => mul_nonneg (HFKA.pathWeight_nonneg _ _ _ _) (hW0 _)
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (measurable_insIntegrand (fun _ => 1) hG W hW _ _ X Z).aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro ω
  rw [HFKA.pathWeight_zero]
  by_cases hs : ∀ s, bridgePoint ι (fun _ => 1) (addDuration β γ) X Z ω s ∈ G
  · have hm : P ω ∈ survival G := hs
    rw [if_pos hs, one_mul, indicator_of_mem hm]
    rfl
  · have hm : P ω ∉ survival G := hs
    rw [if_neg hs, zero_mul, indicator_of_notMem hm, ENNReal.ofReal_zero]

/-- Signed bounded insertion, unit rates. -/
theorem split_signed_one (G : Set (Euclidean ι)) (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ z, |V z| ≤ M)
    (β γ : Duration) (X Z : Euclidean ι) :
    insMass (fun _ => 1) G V (addDuration β γ) (cutTime β γ) X Z =
      ∫ Y, (zk (fun _ => 1) G β X Y).re * V Y * (zk (fun _ => 1) G γ Y Z).re
        ∂euclideanLaw ι := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  have h₁ := split_nonneg_one G hG (fun z => V z + M) (hV.add measurable_const) (2*M)
    (fun z => by linarith [(abs_le.mp (hb z)).1]) (fun z => by linarith [(abs_le.mp (hb z)).2])
    β γ X Z
  have h₂ := split_nonneg_one G hG (fun _ => M) measurable_const M (fun _ => hM)
    (fun _ => le_rfl) β γ X Z
  have hA : Integrable (fun ω => pathWeight G (fun _ => 0) (addDuration β γ)
      (bridgePoint ι (fun _ => 1) (addDuration β γ) X Z ω) *
      (V (bridgePoint ι (fun _ => 1) (addDuration β γ) X Z ω (cutTime β γ)) + M))
      (bridgeNoiseLaw ι) :=
    insIntegrand_integrable (fun _ => 1) hG (fun z => V z + M) (hV.add measurable_const) (2*M)
      (fun z => by rw [abs_le]; constructor <;> linarith [(abs_le.mp (hb z)).1,
        (abs_le.mp (hb z)).2]) (addDuration β γ) (cutTime β γ) X Z
  have hB : Integrable (fun ω => pathWeight G (fun _ => 0) (addDuration β γ)
      (bridgePoint ι (fun _ => 1) (addDuration β γ) X Z ω) * M) (bridgeNoiseLaw ι) :=
    insIntegrand_integrable (fun _ => 1) hG (fun _ => M) measurable_const M
      (fun _ => by rw [abs_of_nonneg hM]) (addDuration β γ) (cutTime β γ) X Z
  have hlhs : insMass (fun _ => 1) G V (addDuration β γ) (cutTime β γ) X Z =
      insMass (fun _ => 1) G (fun z => V z + M) (addDuration β γ) (cutTime β γ) X Z -
      insMass (fun _ => 1) G (fun _ => M) (addDuration β γ) (cutTime β γ) X Z := by
    simp only [insMass]
    rw [← mul_sub, ← integral_sub hA hB]
    congr 2
    funext ω
    ring
  rw [hlhs, h₁.2, h₂.2, ← integral_sub h₁.1 h₂.1]
  congr 1
  funext Y
  ring

end SFLean.Full.W.UFK16O
