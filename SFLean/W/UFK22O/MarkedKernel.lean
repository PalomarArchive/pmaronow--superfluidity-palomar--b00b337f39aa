module

public import SFLean.W.UFK22O.MarkedMass

@[expose] public section

/-! The signed marked kernel: the zero-field bridge kernel with a bounded real potential
evaluated at one intermediate time. Bounds, measurability and the cut-time identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK22O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

def markedKernel (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (G : Set (Periodic ι L)) (V : Periodic ι L → ℝ) (t : Duration) (u : Time)
    (x y : Periodic ι L) : ℝ :=
  (markedMass ι L κ G (fun z => max (V z) 0) t u x y).toReal -
    (markedMass ι L κ G (fun z => max (-V z) 0) t u x y).toReal

theorem periodicMass_zero_def (κ : ι → ℝ) (G : Set (Periodic ι L)) (t : Duration)
    (x y : Periodic ι L) :
    periodicMass ι L κ G (fun _ => 0) t x y =
      ∑' k : ι → ℤ, ENNReal.ofReal (gaussianDensity ι κ t (basePoint ι L x) (liftPoint ι L y k) *
        ∫ noise, pathWeight G (fun _ => 0) t
          (HFKA.periodicBridgePath ι L κ t (basePoint ι L x) (liftPoint ι L y k) noise)
            ∂bridgeNoiseLaw ι) := rfl

theorem markedMass_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (W : Periodic ι L → ℝ) (hW : Measurable W) (hW0 : ∀ z, 0 ≤ W z)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ z, W z ≤ C) (t : Duration) (u : Time) (x y : Periodic ι L) :
    markedMass ι L κ G W t u x y ≤
      ENNReal.ofReal C * periodicMass ι L κ G (fun _ => 0) t x y := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  rw [periodicMass_zero_def, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  let X := basePoint ι L x
  let Y := liftPoint ι L y k
  have hg := HFKA.gaussianDensity_nonneg ι κ hκ t X Y
  have hp := HFKA.measurable_periodicBridgePath ι L κ t X Y
  have hw0 : Integrable (fun noise => pathWeight G (fun _ => 0) t
      (HFKA.periodicBridgePath ι L κ t X Y noise)) (bridgeNoiseLaw ι) :=
    HFKA.bridgeWeight_integrable (bridgeNoiseLaw ι) G hG (fun _ => 0) measurable_const 0
      (by intro _; simp) t _ hp
  have hi := markedExpectation_integrable κ G hG W hW C
    (fun z => by rw [abs_of_nonneg (hW0 z)]; exact hC z) t u X Y
  have hle : markedExpectation ι L κ G W t u X Y ≤
      C * ∫ noise, pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X Y noise)
        ∂bridgeNoiseLaw ι := by
    rw [← integral_const_mul]
    apply integral_mono hi (hw0.const_mul C)
    intro noise
    have h := (markedIntegrand_bound G W hW0 C hC t
      (HFKA.periodicBridgePath ι L κ t X Y noise) u).2
    simpa only [mul_comm C] using h
  rw [← ENNReal.ofReal_mul hC0]
  apply ENNReal.ofReal_le_ofReal
  calc gaussianDensity ι κ t X Y * markedExpectation ι L κ G W t u X Y ≤
        gaussianDensity ι κ t X Y * (C * ∫ noise, pathWeight G (fun _ => 0) t
          (HFKA.periodicBridgePath ι L κ t X Y noise) ∂bridgeNoiseLaw ι) :=
      mul_le_mul_of_nonneg_left hle hg
    _ = _ := by ring

theorem periodicMass_zero_ne_top (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (t : Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G (fun _ => 0) t x y ≠ ⊤ :=
  HFKA.PeriodicMassFinitenessStatement_holds ι L κ hκ G hG (fun _ => 0)
    measurable_const 0 le_rfl (by intro _; simp) t x y

theorem markedMass_toReal_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (W : Periodic ι L → ℝ) (hW : Measurable W) (hW0 : ∀ z, 0 ≤ W z)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ z, W z ≤ C) (t : Duration) (u : Time)
    (x y : Periodic ι L) :
    (markedMass ι L κ G W t u x y).toReal ≤
      C * (periodicMass ι L κ G (fun _ => 0) t x y).toReal := by
  have h := markedMass_le κ hκ G hG W hW hW0 C hC0 hC t u x y
  have hn := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
    (periodicMass_zero_ne_top κ hκ G hG t x y)
  calc _ ≤ (ENNReal.ofReal C * periodicMass ι L κ G (fun _ => 0) t x y).toReal :=
        ENNReal.toReal_mono hn h
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]

theorem markedKernel_abs_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, |V z| ≤ M) (t : Duration) (u : Time) (x y : Periodic ι L) :
    |markedKernel ι L κ G V t u x y| ≤
      M * (periodicMass ι L κ G (fun _ => 0) t x y).toReal := by
  have h₁ := markedMass_toReal_le κ hκ G hG (fun z => max (V z) 0)
    (hV.max measurable_const) (fun _ => le_max_right _ _) M hM
    (fun z => max_le (le_of_abs_le (hb z)) hM) t u x y
  have h₂ := markedMass_toReal_le κ hκ G hG (fun z => max (-V z) 0)
    (hV.neg.max measurable_const) (fun _ => le_max_right _ _) M hM
    (fun z => max_le (by have := neg_abs_le (V z); linarith [hb z]) hM) t u x y
  have p₁ := (markedMass ι L κ G (fun z => max (V z) 0) t u x y).toReal_nonneg
  have p₂ := (markedMass ι L κ G (fun z => max (-V z) 0) t u x y).toReal_nonneg
  unfold markedKernel
  rw [abs_le]
  constructor <;> linarith

theorem measurable_markedMass (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (W : Periodic ι L → ℝ) (hW : Measurable W) (t : Duration) :
    Measurable (fun p : Time × (Periodic ι L × Periodic ι L) =>
      markedMass ι L κ G W t p.1 p.2.1 p.2.2) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hE : Measurable (fun q : (Euclidean ι × Euclidean ι) × Time =>
      markedExpectation ι L κ G W t q.2 q.1.1 q.1.2) :=
    (measurable_markedIntegrand κ G hG W hW t).stronglyMeasurable.integral_prod_right'.measurable
  have hg : Measurable (fun z : Euclidean ι × Euclidean ι => gaussianDensity ι κ t z.1 z.2) := by
    apply Continuous.measurable
    unfold gaussianDensity
    fun_prop
  have hrep := HFKA06.measurable_periodicRepresentative ι L
  unfold markedMass
  apply Measurable.ennreal_tsum
  intro k
  have hlift : Measurable (fun p : Time × (Periodic ι L × Periodic ι L) =>
      (basePoint ι L p.2.1, liftPoint ι L p.2.2 k)) := by
    apply Measurable.prodMk
    · exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp (hrep.comp (measurable_fst.comp measurable_snd))
    · apply (WithLp.measurable_toLp 2 (ι → ℝ)).comp
      exact Measurable.of_eval fun i =>
        (((measurable_pi_apply i).comp hrep).comp (measurable_snd.comp measurable_snd)).add_const _
  exact ((hg.comp hlift).mul (hE.comp (hlift.prodMk measurable_fst))).ennreal_ofReal

theorem measurable_markedKernel (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (t : Duration) :
    Measurable (fun p : Time × (Periodic ι L × Periodic ι L) =>
      markedKernel ι L κ G V t p.1 p.2.1 p.2.2) :=
  (measurable_markedMass κ G hG _ (hV.max measurable_const) t).ennreal_toReal.sub
    (measurable_markedMass κ G hG _ (hV.neg.max measurable_const) t).ennreal_toReal

attribute [local irreducible] periodicMass

/-- Real form of the marked convolution for a nonnegative bounded weight. -/
theorem markedMass_toReal_convolution (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (W : Periodic ι L → ℝ) (hW : Measurable W) (hW0 : ∀ z, 0 ≤ W z) (C : ℝ)
    (hC : ∀ z, W z ≤ C) (s t : Duration) (x y : Periodic ι L) :
    (markedMass ι L κ G W (addDuration s t) (PATH018.cutTime s t) x y).toReal =
      ∫ z, (periodicMass ι L κ G (fun _ => 0) s x z).toReal * W z *
        (periodicMass ι L κ G (fun _ => 0) t z y).toReal ∂periodicLaw ι L := by
  have hs : Measurable (fun z : Periodic ι L => periodicMass ι L κ G (fun _ => 0) s x z) :=
    (HFKA06.measurable_periodicMass_zero ι L κ G hG s).comp
      (show Measurable (fun z : Periodic ι L => (x,z)) from
        measurable_const.prodMk measurable_id)
  have ht : Measurable (fun z : Periodic ι L => periodicMass ι L κ G (fun _ => 0) t z y) :=
    (HFKA06.measurable_periodicMass_zero ι L κ G hG t).comp
      (show Measurable (fun z : Periodic ι L => (z,y)) from
        measurable_id.prodMk measurable_const)
  have hF : Measurable (fun z => periodicMass ι L κ G (fun _ => 0) s x z *
      ENNReal.ofReal (W z) * periodicMass ι L κ G (fun _ => 0) t z y) :=
    (hs.mul hW.ennreal_ofReal).mul ht
  rw [markedMass_convolution κ hκ G hG W hW hW0 C hC s t x y,
    ← integral_toReal hF.aemeasurable
      (ae_of_all _ fun z => lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (periodicMass_zero_ne_top κ hκ G hG s x z) ENNReal.ofReal_ne_top)
        (periodicMass_zero_ne_top κ hκ G hG t z y)))]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hW0 z)]

theorem periodicMass_toReal_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Duration) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Set (Periodic ι L)), IsOpen G → ∀ x y : Periodic ι L,
      (periodicMass ι L κ G (fun _ => 0) t x y).toReal ≤ C := by
  obtain ⟨C, hC0, hC⟩ := HFKA06.periodicKernel_zero_uniform_bound ι L κ hκ t
  refine ⟨C, hC0, fun G hG x y => ?_⟩
  have h := hC G hG x y
  rwa [HFKA06.periodicKernel_zero_eq ι L κ hκ G hG, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg] at h

/-- The cut-time identity for a signed bounded potential, in complex kernel form. -/
theorem markedKernel_cut (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ z, |V z| ≤ M) (s t : Duration) (x y : Periodic ι L) :
    (markedKernel ι L κ G V (addDuration s t) (PATH018.cutTime s t) x y : ℂ) =
      ∫ z, periodicKernel ι L κ G (fun _ => 0) s x z * (V z : ℂ) *
        periodicKernel ι L κ G (fun _ => 0) t z y ∂periodicLaw ι L := by
  let : IsFiniteMeasure (periodicLaw ι L) := HFKA06.periodicLaw_finite ι L
  obtain ⟨Cs, hCs0, hCs⟩ := periodicMass_toReal_le (L := L) κ hκ s
  obtain ⟨Ct, hCt0, hCt⟩ := periodicMass_toReal_le (L := L) κ hκ t
  have hs : Measurable (fun z : Periodic ι L =>
      (periodicMass ι L κ G (fun _ => 0) s x z).toReal) :=
    ((HFKA06.measurable_periodicMass_zero ι L κ G hG s).comp
      (show Measurable (fun z : Periodic ι L => (x,z)) from
        measurable_const.prodMk measurable_id)).ennreal_toReal
  have ht : Measurable (fun z : Periodic ι L =>
      (periodicMass ι L κ G (fun _ => 0) t z y).toReal) :=
    ((HFKA06.measurable_periodicMass_zero ι L κ G hG t).comp
      (show Measurable (fun z : Periodic ι L => (z,y)) from
        measurable_id.prodMk measurable_const)).ennreal_toReal
  have hint (W : Periodic ι L → ℝ) (hW : Measurable W) (hWb : ∀ z, |W z| ≤ M) :
      Integrable (fun z => (periodicMass ι L κ G (fun _ => 0) s x z).toReal * W z *
        (periodicMass ι L κ G (fun _ => 0) t z y).toReal) (periodicLaw ι L) := by
    have hm : Measurable (fun z => (periodicMass ι L κ G (fun _ => 0) s x z).toReal * W z *
        (periodicMass ι L κ G (fun _ => 0) t z y).toReal) := (hs.mul hW).mul ht
    apply (integrable_const (Cs * M * Ct)).mono' hm.aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul (mul_le_mul (hCs G hG x z) (hWb z) (abs_nonneg _) hCs0)
      (hCt G hG z y) ENNReal.toReal_nonneg (mul_nonneg hCs0 hM)
  have hVp : Measurable (fun z => max (V z) 0) := hV.max measurable_const
  have hVn : Measurable (fun z => max (-V z) 0) := hV.neg.max measurable_const
  have hp : ∀ z, |max (V z) 0| ≤ M := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_of_abs_le (hb z)) hM
  have hn : ∀ z, |max (-V z) 0| ≤ M := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by have := neg_abs_le (V z); linarith [hb z]) hM
  have hreal : markedKernel ι L κ G V (addDuration s t) (PATH018.cutTime s t) x y =
      ∫ z, (periodicMass ι L κ G (fun _ => 0) s x z).toReal * V z *
        (periodicMass ι L κ G (fun _ => 0) t z y).toReal ∂periodicLaw ι L := by
    unfold markedKernel
    rw [markedMass_toReal_convolution κ hκ G hG _ hVp
        (fun _ => le_max_right _ _) M (fun z => (le_abs_self _).trans (hp z)) s t x y,
      markedMass_toReal_convolution κ hκ G hG _ hVn
        (fun _ => le_max_right _ _) M (fun z => (le_abs_self _).trans (hn z)) s t x y,
      ← integral_sub (hint _ hVp hp) (hint _ hVn hn)]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    have hv : max (V z) 0 - max (-V z) 0 = V z := by
      rcases le_total 0 (V z) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    simp only
    rw [← sub_mul, ← mul_sub, hv]
  rw [hreal, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [HFKA06.periodicKernel_zero_eq ι L κ hκ G hG]
  push_cast
  ring

end SFLean.Full.W.UFK22O
