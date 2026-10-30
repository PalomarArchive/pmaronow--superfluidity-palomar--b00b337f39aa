module

public import SFLean.Full.Contrib.UFK.EuclideanFieldLeaves
public import SFLean.Full.Contrib.UFK15.Endpoint
public import SFLean.W.HFKA03.Kernels
public import SFLean.W.HFKA.BridgeWeights

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK15

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA SFLean.Full.Contrib.HFKA05
open SFLean.Full.Contrib.UFK SFLean.Full.Contrib.UFK15
open SFLean.Full.W.HFKA SFLean.Full.W.HFKA03

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem euclideanFieldKernel_norm_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    ‖euclideanKernel ι κ G V t x y‖ ≤
      Real.exp (M*t.val) * gaussianDensity ι κ t x y := by
  letI : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hweight := bridgeWeight_integral_le (bridgeNoiseLaw ι) G hG V hV M hbound t
    (euclideanBridgePath ι κ t x y) (measurable_euclideanBridgePath ι κ t x y)
  have hweight' : ∫ noise, pathWeight G V t
      (bridgePoint ι κ t x y noise) ∂bridgeNoiseLaw ι ≤ Real.exp (M*t.val) := by
    simpa only [euclideanBridgePath, ContinuousMap.coe_mk] using hweight
  have hweight0 : 0 ≤ ∫ noise, pathWeight G V t
      (euclideanBridgePath ι κ t x y noise) ∂bridgeNoiseLaw ι :=
    integral_nonneg fun noise => pathWeight_nonneg G V t
      (euclideanBridgePath ι κ t x y noise)
  have hweight0' : 0 ≤ ∫ noise, pathWeight G V t
      (bridgePoint ι κ t x y noise) ∂bridgeNoiseLaw ι := by
    simpa only [euclideanBridgePath, ContinuousMap.coe_mk] using hweight0
  have hgauss := gaussianDensity_nonneg ι κ hκ t x y
  change ‖((gaussianDensity ι κ t x y *
    ∫ noise, pathWeight G V t (bridgePoint ι κ t x y noise) ∂bridgeNoiseLaw ι : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hgauss hweight0')]
  calc
    gaussianDensity ι κ t x y *
        ∫ noise, pathWeight G V t (bridgePoint ι κ t x y noise) ∂bridgeNoiseLaw ι
        ≤ gaussianDensity ι κ t x y * Real.exp (M*t.val) :=
      mul_le_mul_of_nonneg_left hweight' hgauss
    _ = Real.exp (M*t.val) * gaussianDensity ι κ t x y := by ring

private theorem euclideanFieldKernel_measurable (κ : ι → ℝ)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) :
    Measurable (fun z : Euclidean ι × Euclidean ι =>
      euclideanKernel ι κ G V t z.1 z.2) := by
  letI : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hW := (measurable_pathWeight G hG V hV M hbound t).comp
    (measurable_jointBridge κ t)
  have hI := (hW.stronglyMeasurable.integral_prod_right'
    (ν := bridgeNoiseLaw ι)).measurable
  exact Complex.measurable_ofReal.comp
    ((gaussianDensity_continuous κ t).measurable.mul hI)

private theorem field_growth_positive (hend : EuclideanGaussianSchurStatement)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (hG : IsOpen G)
    (hzero : euclideanZeroEnergy ι κ G) (V : Euclidean ι → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M)
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G))
    (hpair : KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι κ G V) P)
    (t : ℝ) (ht : 0 < t)
    (f : Operators.physicalSpace (euclideanFormDomain ι G)) :
    ‖P t f‖ ≤ Real.exp (M*t) * ‖f‖ := by
  let q : ℝ := Real.exp (M*t)
  let c : ℝ := Real.exp (-(M*t))
  let u : Operators.physicalSpace (euclideanFormDomain ι G) := P t f
  let k : Euclidean ι × Euclidean ι → ℂ := fun z =>
    (c : ℂ) * euclideanKernel ι κ G V ⟨t, ht⟩ z.1 z.2
  have hq : 0 < q := Real.exp_pos _
  have hc : 0 < c := Real.exp_pos _
  have hqc : q*c = 1 := by
    dsimp [q, c]
    rw [← Real.exp_add]
    simp
  have hkmeas : Measurable k := by
    exact (euclideanFieldKernel_measurable κ G hG V hV M hbound ⟨t, ht⟩).const_mul c
  have hkbound (z : Euclidean ι × Euclidean ι) :
      ‖k z‖ ≤ gaussianDensity ι κ ⟨t, ht⟩ z.1 z.2 := by
    change ‖(c : ℂ) * euclideanKernel ι κ G V ⟨t, ht⟩ z.1 z.2‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc]
    calc
      c * ‖euclideanKernel ι κ G V ⟨t, ht⟩ z.1 z.2‖ ≤
          c * (Real.exp (M*t) * gaussianDensity ι κ ⟨t, ht⟩ z.1 z.2) :=
        mul_le_mul_of_nonneg_left
          (euclideanFieldKernel_norm_le κ hκ G hG V hV M hbound ⟨t, ht⟩ z.1 z.2)
          hc.le
      _ = gaussianDensity ι κ ⟨t, ht⟩ z.1 z.2 := by
        dsimp [q] at hqc
        have hqc' : c * Real.exp (M*t) = 1 := by nlinarith [hqc]
        rw [← mul_assoc, hqc', one_mul]
  have hpairf := hpair t ht f u
  have hki : Integrable (kernelPair (euclideanLaw ι) (Function.curry k) f u)
      ((euclideanLaw ι).prod (euclideanLaw ι)) := by
    have heq : kernelPair (euclideanLaw ι) (Function.curry k) f u = fun z =>
        (c : ℂ) * kernelPair (euclideanLaw ι)
          (euclideanKernel ι κ G V ⟨t, ht⟩) f u z := by
      funext z
      simp only [kernelPair, Function.curry_apply, k]
      ring
    rw [heq]
    exact hpairf.1.const_mul _
  have hschur := hend ι κ hκ ⟨t, ht⟩ k hkmeas hkbound f u hki
  have hscale : ∫ z, kernelPair (euclideanLaw ι)
      (euclideanKernel ι κ G V ⟨t, ht⟩) f u z
      ∂((euclideanLaw ι).prod (euclideanLaw ι)) =
      (q : ℂ) * ∫ z, kernelPair (euclideanLaw ι) (Function.curry k) f u z
        ∂((euclideanLaw ι).prod (euclideanLaw ι)) := by
    have heq : kernelPair (euclideanLaw ι) (euclideanKernel ι κ G V ⟨t, ht⟩) f u =
        fun z => (q : ℂ) * kernelPair (euclideanLaw ι) (Function.curry k) f u z := by
      funext z
      have hqC : (q : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hqc
      simp only [kernelPair, Function.curry_apply, k]
      calc
        star ((u : EuclideanL2 ι) z.1) * euclideanKernel ι κ G V ⟨t, ht⟩ z.1 z.2 *
            (f : EuclideanL2 ι) z.2 =
            ((q : ℂ) * (c : ℂ)) *
              (star ((u : EuclideanL2 ι) z.1) *
                euclideanKernel ι κ G V ⟨t, ht⟩ z.1 z.2 * (f : EuclideanL2 ι) z.2) := by
          rw [hqC]
          simp
        _ = (q : ℂ) *
            (star ((u : EuclideanL2 ι) z.1) * (c : ℂ) *
              (euclideanKernel ι κ G V ⟨t, ht⟩ z.1 z.2 * (f : EuclideanL2 ι) z.2)) := by ring
        _ = (q : ℂ) * kernelPair (euclideanLaw ι) (Function.curry k) f u z := by
          simp only [kernelPair, Function.curry_apply, k]
          ring
    rw [heq]
    rw [integral_const_mul]
  have hmat : ‖inner ℂ u (P t f)‖ ≤ q * (‖f‖ * ‖u‖) := by
    rw [hpairf.2, hscale]
    calc
      ‖(q : ℂ) * ∫ z, kernelPair (euclideanLaw ι) (Function.curry k) f u z
          ∂((euclideanLaw ι).prod (euclideanLaw ι))‖ =
          q * ‖∫ z, kernelPair (euclideanLaw ι) (Function.curry k) f u z
            ∂((euclideanLaw ι).prod (euclideanLaw ι))‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
      _ ≤ q * (‖f‖ * ‖u‖) := mul_le_mul_of_nonneg_left hschur (le_of_lt hq)
  have hsq : ‖u‖^2 ≤ q * (‖f‖ * ‖u‖) := by
    have hself : (inner ℂ u u).re = ‖u‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
    calc
      ‖u‖^2 = (inner ℂ u u).re := hself.symm
      _ ≤ ‖inner ℂ u u‖ := Complex.re_le_norm _
      _ ≤ q * (‖f‖ * ‖u‖) := by simpa [u] using hmat
  have hnonneg : 0 ≤ q * ‖f‖ := mul_nonneg hq.le (norm_nonneg _)
  by_contra hnot
  have hlt : q * ‖f‖ < ‖u‖ := lt_of_not_ge hnot
  have hu : 0 < ‖u‖ := lt_of_le_of_lt hnonneg hlt
  have hmul := mul_lt_mul_of_pos_right hlt hu
  nlinarith [hsq]

/-- The field-potential estimate follows from the Gaussian endpoint Schur
bound. The remaining endpoint estimate is stated separately in
`Contrib.UFK15.EuclideanGaussianSchurStatement`. -/
theorem EuclideanFieldGrowthStatement_of_endpoint
    (hend : EuclideanGaussianSchurStatement) : EuclideanFieldGrowthStatement := by
  intro ι _ _ κ hκ G hG hzero V hV M hM hbound P hpair hnonpos t ht f
  by_cases htp : 0 < t
  · exact field_growth_positive hend κ hκ G hG hzero V hV M hM hbound P hpair t htp f
  · have hteq : t = 0 := le_antisymm (le_of_not_gt htp) ht
    subst t
    rw [hnonpos 0 le_rfl]
    simp

end SFLean.Full.W.UFK15
