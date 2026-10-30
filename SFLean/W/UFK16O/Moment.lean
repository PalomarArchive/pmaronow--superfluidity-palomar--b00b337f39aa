module

public import SFLean.W.UFK16O.MomentKernel

@[expose] public section

/-! Proof of the linear bridge-moment identity of UFK16S. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK16O

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem firstMomentKernel_measurable (κ : ι → ℝ) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (τ : Duration) :
    Measurable (fun z : Euclidean ι × Euclidean ι =>
      Contrib.UFK16S.firstMomentKernel ι κ G V τ z.1 z.2) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := noiseLaw_probability
  have hW := (HFKA05.measurable_pathMomentTerm G hG V hV τ 1).comp
    (HFKA03.measurable_jointBridge κ τ)
  have hI := (hW.stronglyMeasurable.integral_prod_right' (ν := bridgeNoiseLaw ι)).measurable
  exact Complex.measurable_ofReal.comp
    ((HFKA03.gaussianDensity_continuous κ τ).measurable.mul hI)

theorem firstMomentKernel_norm_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) {G : Set (Euclidean ι)}
    (hG : IsOpen G) (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, |V z| ≤ M) (τ : Duration) (x y : Euclidean ι) :
    ‖Contrib.UFK16S.firstMomentKernel ι κ G V τ x y‖ ≤
      (M * τ.val) * gaussianDensity ι κ τ x y := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := noiseLaw_probability
  have hg := HFKA.gaussianDensity_nonneg ι κ hκ τ x y
  have hI := HFKA05.bridgeMoment_integral_abs_le (bridgeNoiseLaw ι) G hG V hV M hM hb τ
    (HFKA.euclideanBridgePath ι κ τ x y) (HFKA.measurable_euclideanBridgePath ι κ τ x y) 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hI
  unfold Contrib.UFK16S.firstMomentKernel
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg, mul_comm (M * τ.val)]
  exact mul_le_mul_of_nonneg_left hI hg

theorem EuclideanLinearBridgeMomentStatement_holds :
    Contrib.UFK16S.EuclideanLinearBridgeMomentStatement := by
  intro ι _ _ κ hκ G hG V hV M hM hb P₀ hp₀ he₀ B f g t ht
  let : SigmaFinite (euclideanLaw ι) := euclideanLaw_sigmaFinite
  let : IsProbabilityMeasure Fix2.OP.timeLaw := timeLaw_probability
  let τ : Duration := ⟨t, ht⟩
  have hJm := firstMomentKernel_measurable κ hG V hV τ
  have hpairJ := kernelPair_of_le κ hκ τ (Contrib.UFK16S.firstMomentKernel ι κ G V τ) hJm
    (M * t) (mul_nonneg hM ht.le) (firstMomentKernel_norm_le κ hκ hG V hV M hM hb τ)
    (g : EuclideanL2 ι) (f : EuclideanL2 ι)
  refine ⟨hpairJ.1, ?_⟩
  -- the time-resolved integrand
  have hΦm : Measurable (fun q : (Euclidean ι × Euclidean ι) × Time =>
      star ((f : EuclideanL2 ι) q.1.1) * ((insMass κ G V τ q.2 q.1.1 q.1.2 : ℝ) : ℂ) *
        (g : EuclideanL2 ι) q.1.2) :=
    ((continuous_star.measurable.comp
      ((Lp.stronglyMeasurable (f : EuclideanL2 ι)).measurable.comp
        (measurable_fst.comp measurable_fst))).mul
      (Complex.measurable_ofReal.comp (measurable_insMass κ hG V hV τ))).mul
      ((Lp.stronglyMeasurable (g : EuclideanL2 ι)).measurable.comp
        (measurable_snd.comp measurable_fst))
  have hdom := (gaussPair κ hκ τ (g : EuclideanL2 ι) (f : EuclideanL2 ι)).1
  have hΦ : Integrable (fun q : (Euclidean ι × Euclidean ι) × Time =>
      star ((f : EuclideanL2 ι) q.1.1) * ((insMass κ G V τ q.2 q.1.1 q.1.2 : ℝ) : ℂ) *
        (g : EuclideanL2 ι) q.1.2)
      (((euclideanLaw ι).prod (euclideanLaw ι)).prod Fix2.OP.timeLaw) := by
    apply ((hdom.const_mul M).mul_prod (integrable_const (1 : ℝ))).mono'
      hΦm.aestronglyMeasurable
    apply Eventually.of_forall
    intro q
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_one]
    have h1 := insMass_abs_le κ hκ hG V hV M hb τ q.2 q.1.1 q.1.2
    calc
      ‖(f : EuclideanL2 ι) q.1.1‖ * |insMass κ G V τ q.2 q.1.1 q.1.2| *
          ‖(g : EuclideanL2 ι) q.1.2‖ ≤
          ‖(f : EuclideanL2 ι) q.1.1‖ * (M * gaussianDensity ι κ τ q.1.1 q.1.2) *
            ‖(g : EuclideanL2 ι) q.1.2‖ := by gcongr
      _ = _ := by ring
  have hJ : ∀ z : Euclidean ι × Euclidean ι,
      kernelPair (euclideanLaw ι) (Contrib.UFK16S.firstMomentKernel ι κ G V τ)
        (g : EuclideanL2 ι) (f : EuclideanL2 ι) z =
      -(t : ℂ) * ∫ u, star ((f : EuclideanL2 ι) z.1) *
        ((insMass κ G V τ u z.1 z.2 : ℝ) : ℂ) * (g : EuclideanL2 ι) z.2 ∂Fix2.OP.timeLaw := by
    intro z
    simp only [kernelPair]
    rw [firstMomentKernel_eq κ hG V hV M hb τ z.1 z.2, integral_mul_const, integral_const_mul,
      integral_complex_ofReal]
    push_cast
    ring
  -- the reflected time integrand is continuous
  have hcont : Continuous (fun s : Time => inner ℂ f
      (P₀ (t * s.val) (B (P₀ (t * (1 - s.val)) g)))) := by
    have h1 : Continuous (fun s : Time => P₀ (t * (1 - s.val)) g) :=
      UFK.contraction_varying_continuous he₀ (fun s : Time => t * (1 - s.val)) (by fun_prop)
        (fun s => mul_nonneg ht.le (sub_nonneg.mpr s.2.2)) (fun _ => g) continuous_const
    have h2 : Continuous (fun s : Time => P₀ (t * s.val) (B (P₀ (t * (1 - s.val)) g))) :=
      UFK.contraction_varying_continuous he₀ (fun s : Time => t * s.val) (by fun_prop)
        (fun s => mul_nonneg ht.le s.2.1) _ (B.continuous.comp h1)
    exact continuous_const.inner h2
  have hrefl := timeLaw_reflect _ hcont
  calc
    _ = ∫ z, -(t : ℂ) * ∫ u, star ((f : EuclideanL2 ι) z.1) *
          ((insMass κ G V τ u z.1 z.2 : ℝ) : ℂ) * (g : EuclideanL2 ι) z.2 ∂Fix2.OP.timeLaw
          ∂((euclideanLaw ι).prod (euclideanLaw ι)) := by
      congr 1
      funext z
      exact hJ z
    _ = -(t : ℂ) * ∫ u, ∫ z, star ((f : EuclideanL2 ι) z.1) *
          ((insMass κ G V τ u z.1 z.2 : ℝ) : ℂ) * (g : EuclideanL2 ι) z.2
          ∂((euclideanLaw ι).prod (euclideanLaw ι)) ∂Fix2.OP.timeLaw := by
      rw [integral_const_mul]
      congr 1
      exact integral_integral_swap hΦ
    _ = -(t : ℂ) * ∫ u, inner ℂ f (P₀ (t * u.val) (B (P₀ (t * (1 - u.val)) g)))
          ∂Fix2.OP.timeLaw := by
      congr 1
      apply integral_congr_ae
      filter_upwards [timeLaw_interior] with u hu
      have hsplit : ∀ x y, insMass κ G V τ u x y =
          ∫ w, (zk κ G (leftDur τ u hu.1) x w).re * V w *
            (zk κ G (rightDur τ u hu.2) w y).re ∂euclideanLaw ι :=
        fun x y => split_general κ hκ G hG V hV M hb τ u hu.1 hu.2 x y
      simp only [hsplit]
      exact pairing_split κ hκ hG V hV M hb P₀ hp₀ (leftDur τ u hu.1) (rightDur τ u hu.2)
        (he₀.2.2.2.1 _ (mul_nonneg ht.le u.2.1)) f g
    _ = _ := by
      congr 1
      rw [← hrefl]
      congr 1
      funext s
      simp only [HFKA05.duhamelAverage, unitInterval.coe_symm_eq, sub_sub_cancel]

end SFLean.Full.W.UFK16O
