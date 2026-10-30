module

public import SFLean.W.UFK12S.KernelMass
public import SFLean.W.UFK12S.PathSplit

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK12S
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK12S SFLean.Full.Defs.Paths

theorem continuous_splitPath {X : Type*} [TopologicalSpace X] (s t : Duration) :
    Continuous (splitPath (X := X) s t) := by
  exact (ContinuousMap.continuous_precomp
    ⟨prefixTime s t, by unfold prefixTime; fun_prop⟩).prodMk
      (ContinuousMap.continuous_precomp
        ⟨suffixTime s t, by unfold suffixTime; fun_prop⟩)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem weightedBridgeMass_split (hbridge : EuclideanBridgeDisintegrationStatement)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ)
    (hbound : ∀ x, |V x| ≤ M) (s t : Duration) (x z : Euclidean ι) :
    weightedBridgeMass κ G V (addDuration s t) x z =
      ∫⁻ y, weightedBridgeMass κ G V s x y * weightedBridgeMass κ G V t y z
        ∂euclideanLaw ι := by
  let F : C(Time, Euclidean ι) × C(Time, Euclidean ι) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (pathWeight G V s p.1) *
      ENNReal.ofReal (pathWeight G V t p.2)
  let K := fun y =>
    (euclideanBridgeMeasure ι κ s x y).prod (euclideanBridgeMeasure ι κ t y z)
  have hs := (HFKA.measurable_pathWeight G hG V hV M hbound s).ennreal_ofReal
  have ht := (HFKA.measurable_pathWeight G hG V hV M hbound t).ennreal_ofReal
  have hF : Measurable F := (hs.comp measurable_fst).mul (ht.comp measurable_snd)
  have hK : Measurable K := PATH012.measurable_family_prod
    (measurable_euclideanBridgeMeasure κ s).of_uncurry_left
    (measurable_euclideanBridgeMeasure κ t).of_uncurry_right
    (fun y => euclideanBridgeMeasure_finite κ s x y)
    (fun y => euclideanBridgeMeasure_finite κ t y z)
  calc
    _ = ∫⁻ p, F p ∂(euclideanBridgeMeasure ι κ (addDuration s t) x z).map
        (splitPath s t) := by
      rw [lintegral_map hF (continuous_splitPath s t).measurable]
      apply lintegral_congr
      intro p
      rw [pathWeight_split G V hV M hbound s t p,
        ENNReal.ofReal_mul (HFKA.pathWeight_nonneg G V s _)]
      rfl
    _ = ∫⁻ p, F p ∂(euclideanLaw ι).bind K := by
      rw [hbridge ι κ hκ s t x z]
    _ = ∫⁻ y, ∫⁻ p, F p ∂K y ∂euclideanLaw ι :=
      Measure.lintegral_bind hK.aemeasurable hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      let : IsFiniteMeasure (euclideanBridgeMeasure ι κ s x y) :=
        euclideanBridgeMeasure_finite κ s x y
      let : IsFiniteMeasure (euclideanBridgeMeasure ι κ t y z) :=
        euclideanBridgeMeasure_finite κ t y z
      exact lintegral_prod_mul hs.aemeasurable ht.aemeasurable

theorem euclideanKernel_mass_convolution (hbridge : EuclideanBridgeDisintegrationStatement)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ)
    (hbound : ∀ x, |V x| ≤ M) (s t : Duration) (x z : Euclidean ι) :
    ENNReal.ofReal (euclideanKernel ι κ G V (addDuration s t) x z).re =
      ∫⁻ y, ENNReal.ofReal (euclideanKernel ι κ G V s x y).re *
        ENNReal.ofReal (euclideanKernel ι κ G V t y z).re ∂euclideanLaw ι := by
  simpa only [weightedBridgeMass_eq κ hκ hG V hV M hbound] using
    weightedBridgeMass_split hbridge κ hκ hG V hV M hbound s t x z

theorem euclideanKernel_convolution (hbridge : EuclideanBridgeDisintegrationStatement)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ)
    (hbound : ∀ x, |V x| ≤ M) (s t : Duration) (x z : Euclidean ι) :
    Integrable (fun y => euclideanKernel ι κ G V s x y *
      euclideanKernel ι κ G V t y z) (euclideanLaw ι) ∧
    (∫ y, euclideanKernel ι κ G V s x y * euclideanKernel ι κ G V t y z
      ∂euclideanLaw ι) = euclideanKernel ι κ G V (addDuration s t) x z := by
  let K := euclideanKernel ι κ G V
  have hmass : ENNReal.ofReal (K (addDuration s t) x z).re =
      ∫⁻ y, ENNReal.ofReal (K s x y).re * ENNReal.ofReal (K t y z).re
        ∂euclideanLaw ι :=
    euclideanKernel_mass_convolution hbridge κ hκ hG V hV M hbound s t x z
  have hms : Measurable (fun y => (K s x y).re) :=
    Complex.measurable_re.comp (euclideanKernel_measurable κ hG V hV M hbound s).of_uncurry_left
  have hmt : Measurable (fun y => (K t y z).re) :=
    Complex.measurable_re.comp (euclideanKernel_measurable κ hG V hV M hbound t).of_uncurry_right
  have hm : Measurable (fun y =>
      ENNReal.ofReal (K s x y).re * ENNReal.ofReal (K t y z).re) :=
    hms.ennreal_ofReal.mul hmt.ennreal_ofReal
  have hn (u : Duration) (v w : Euclidean ι) : 0 ≤ (K u v w).re :=
    euclideanKernel_re_nonneg κ hκ G V u v w
  have hreal : (fun y =>
      (ENNReal.ofReal (K s x y).re * ENNReal.ofReal (K t y z).re).toReal) =
      fun y => (K s x y).re * (K t y z).re := by
    funext y
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hn _ _ _)]
  have hi : Integrable (fun y => (K s x y).re * (K t y z).re) (euclideanLaw ι) := by
    rw [← hreal]
    exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable
      (by rw [← hmass]; exact ENNReal.ofReal_ne_top)
  have hr : (∫ y, (K s x y).re * (K t y z).re ∂euclideanLaw ι) =
      (K (addDuration s t) x z).re := by
    rw [← hreal, integral_toReal hm.aemeasurable
      (ae_of_all _ fun _ => ENNReal.mul_lt_top (by simp) (by simp)),
      ← hmass, ENNReal.toReal_ofReal (hn _ _ _)]
  have he : (fun y => K s x y * K t y z) =
      fun y => (((K s x y).re * (K t y z).re : ℝ) : ℂ) := by
    funext y
    rw [Complex.ofReal_mul]
    rfl
  change Integrable (fun y => K s x y * K t y z) (euclideanLaw ι) ∧ _
  refine ⟨by rw [he]; exact hi.ofReal, ?_⟩
  change (∫ y, K s x y * K t y z ∂euclideanLaw ι) = _
  rw [he, integral_complex_ofReal, hr]
  rfl

end SFLean.Full.W.UFK12S
