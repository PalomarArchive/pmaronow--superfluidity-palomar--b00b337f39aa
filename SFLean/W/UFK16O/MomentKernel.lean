module

public import SFLean.W.UFK16O.Pairing
public import SFLean.W.UFK16O.TimeLaw
public import SFLean.Full.Contrib.UFK16S.Moments

@[expose] public section

/-! The first path-moment kernel as a time average of one-point insertions. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK16O

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem timeLaw_probability : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨HFKA.timeLaw_mass⟩

/-- Joint measurability of the insertion integrand in the endpoints, the time and the noise. -/
theorem measurable_insJoint (κ : ι → ℝ) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (τ : Duration) :
    Measurable (fun w : ((Euclidean ι × Euclidean ι) × Time) × (ι → Noise) =>
      pathWeight G (fun _ => 0) τ (bridgePoint ι κ τ w.1.1.1 w.1.1.2 w.2) *
        V (bridgePoint ι κ τ w.1.1.1 w.1.1.2 w.2 w.1.2)) := by
  have hp : Measurable (fun w : ((Euclidean ι × Euclidean ι) × Time) × (ι → Noise) =>
      HFKA.euclideanBridgePath ι κ τ w.1.1.1 w.1.1.2 w.2) :=
    (HFKA03.measurable_jointBridge κ τ).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hw := (HFKA.measurable_pathWeight G hG (fun _ => 0) measurable_const 0 (by simp) τ).comp hp
  have hev : Measurable (fun z : C(Time, Euclidean ι) × Time => z.1 z.2) :=
    (by fun_prop : Continuous (fun z : C(Time, Euclidean ι) × Time => z.1 z.2)).measurable
  have he := hV.comp (hev.comp (hp.prodMk (measurable_snd.comp measurable_fst)))
  exact hw.mul he

theorem measurable_insMass (κ : ι → ℝ) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (τ : Duration) :
    Measurable (fun q : (Euclidean ι × Euclidean ι) × Time =>
      insMass κ G V τ q.2 q.1.1 q.1.2) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := noiseLaw_probability
  have hI := ((measurable_insJoint κ hG V hV τ).stronglyMeasurable.integral_prod_right'
    (ν := bridgeNoiseLaw ι)).measurable
  exact ((HFKA03.gaussianDensity_continuous κ τ).measurable.comp measurable_fst).mul hI

theorem insMass_abs_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ z, |V z| ≤ M)
    (τ : Duration) (u : Time) (x y : Euclidean ι) :
    |insMass κ G V τ u x y| ≤ M * gaussianDensity ι κ τ x y := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := noiseLaw_probability
  have hg := HFKA.gaussianDensity_nonneg ι κ hκ τ x y
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  have hI : |∫ ω, pathWeight G (fun _ => 0) τ (bridgePoint ι κ τ x y ω) *
      V (bridgePoint ι κ τ x y ω u) ∂bridgeNoiseLaw ι| ≤ M := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ _ω, M ∂bridgeNoiseLaw ι := by
        apply norm_integral_le_of_norm_le (integrable_const M)
        apply Eventually.of_forall
        intro ω
        rw [Real.norm_eq_abs, abs_mul, HFKA.pathWeight_zero]
        split
        · simpa using hb _
        · simpa using hM
      _ = M := by simp
  unfold insMass
  rw [abs_mul, abs_of_nonneg hg, mul_comm M]
  exact mul_le_mul_of_nonneg_left hI hg

/-- The first moment kernel is the time average of the one-point insertions. -/
theorem firstMomentKernel_eq (κ : ι → ℝ) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ z, |V z| ≤ M)
    (τ : Duration) (x y : Euclidean ι) :
    Contrib.UFK16S.firstMomentKernel ι κ G V τ x y =
      ((-τ.val * ∫ u, insMass κ G V τ u x y ∂Fix2.OP.timeLaw : ℝ) : ℂ) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := noiseLaw_probability
  let : IsProbabilityMeasure Fix2.OP.timeLaw := timeLaw_probability
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  -- the joint integrand on noise × time
  have hj : Integrable (fun w : (ι → Noise) × Time =>
      pathWeight G (fun _ => 0) τ (bridgePoint ι κ τ x y w.1) *
        V (bridgePoint ι κ τ x y w.1 w.2)) ((bridgeNoiseLaw ι).prod Fix2.OP.timeLaw) := by
    have hm : Measurable (fun w : (ι → Noise) × Time =>
        pathWeight G (fun _ => 0) τ (bridgePoint ι κ τ x y w.1) *
          V (bridgePoint ι κ τ x y w.1 w.2)) :=
      (measurable_insJoint κ hG V hV τ).comp
        (((measurable_const (a := (x, y))).prodMk measurable_snd).prodMk measurable_fst)
    apply (integrable_const M).mono' hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs, abs_mul, HFKA.pathWeight_zero]
    split
    · simpa using hb _
    · simpa using hM
  have hpt : ∀ ω : ι → Noise, HFKA05.pathMomentTerm G V τ 1 (bridgePoint ι κ τ x y ω) =
      -τ.val * ∫ u, pathWeight G (fun _ => 0) τ (bridgePoint ι κ τ x y ω) *
        V (bridgePoint ι κ τ x y ω u) ∂Fix2.OP.timeLaw := by
    intro ω
    rw [integral_const_mul, HFKA.pathWeight_zero]
    unfold HFKA05.pathMomentTerm
    split
    · simp
    · simp
  have hswap := integral_integral_swap (μ := bridgeNoiseLaw ι) (ν := Fix2.OP.timeLaw)
    (f := fun ω u => pathWeight G (fun _ => 0) τ (bridgePoint ι κ τ x y ω) *
      V (bridgePoint ι κ τ x y ω u)) hj
  unfold Contrib.UFK16S.firstMomentKernel insMass
  congr 1
  simp_rw [hpt]
  rw [integral_const_mul, hswap, integral_const_mul]
  ring

end SFLean.Full.W.UFK16O
