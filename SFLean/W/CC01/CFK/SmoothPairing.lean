module

public import SFLean.W.CC01.CFK.CoreLaplace
public import SFLean.W.OPW008.ScalarInjective

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators ComplexConjugate ContDiff

namespace SFLean.Full.W.CC01.CFK

theorem derivative_smooth {N : ℕ} {f : Ambient N → ℂ}
    (hf : ContDiff ℝ ∞ f) (p : Direction N) :
    ContDiff ℝ ∞ (ambientDerivative N f p) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem derivative_compact {N : ℕ} {f : Ambient N → ℂ}
    (hf : HasCompactSupport f) (p : Direction N) :
    HasCompactSupport (ambientDerivative N f p) :=
  hf.fderiv_apply ℝ (EuclideanSpace.basisFun (Direction N) ℝ p)

theorem compact_memLp {N : ℕ} {f : Ambient N → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) : MemLp f 2 (ambientLaw N) := by
  change MemLp _ _ (EuclideanSpace.basisFun (Direction N) ℝ).toBasis.addHaar
  exact hf.memLp_of_hasCompactSupport hc

def negativeLaplacian (N : ℕ) (f : Ambient N → ℂ) : Ambient N → ℂ :=
  - ∑ p : Direction N, ambientDerivative N (ambientDerivative N f p) p

theorem negativeLaplacian_smooth {N : ℕ} {f : Ambient N → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (negativeLaplacian N f) := by
  convert (ContDiff.sum (s := Finset.univ) fun p _ =>
    derivative_smooth (derivative_smooth hf p) p).neg using 1
  funext X
  simp only [negativeLaplacian, Pi.neg_apply, Finset.sum_apply]

theorem negativeLaplacian_compact {N : ℕ} {f : Ambient N → ℂ}
    (hc : HasCompactSupport f) : HasCompactSupport (negativeLaplacian N f) :=
  (HasCompactSupport.finset_sum fun p _ => derivative_compact (derivative_compact hc p) p).neg

theorem negativeLaplacian_memLp {N : ℕ} {f : Ambient N → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (negativeLaplacian N f) 2 (ambientLaw N) :=
  compact_memLp (negativeLaplacian_smooth hf).continuous (negativeLaplacian_compact hc)

theorem inner_toLp_functions {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [hx, hy, RCLike.inner_apply, mul_comm]

theorem smooth_complex_ibp (N : ℕ) (f g : Ambient N → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g)
    (p : Direction N) :
    (∫ X, conj (f X) * ambientDerivative N g p X ∂ambientLaw N) =
      - ∫ X, conj (ambientDerivative N f p X) * g X ∂ambientLaw N := by
  let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hfc : HasCompactSupport (fun X => conj (f X)) := hc.comp_left (by simp)
  have hdc : HasCompactSupport (fun X => conj (ambientDerivative N f p X)) :=
    (derivative_compact hc p).comp_left (by simp)
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := B)
    (((derivative_smooth hf p).continuous.star.mul hg.continuous).integrable_of_hasCompactSupport
      hdc.mul_right)
    ((hf.continuous.star.mul (derivative_smooth hg p).continuous).integrable_of_hasCompactSupport
      hfc.mul_right)
    ((hf.continuous.star.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right)
    (fun X _ => hf.differentiable (by simp) X)
    (fun X _ => hg.differentiable (by simp) X)

theorem derivative_form_pairing (N : ℕ) (U : Set R3) (a : ℝ)
    (f : Ambient N → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (p : Direction N) (u : ContainerJet N) (hu : u ∈ containerFormDomain N U a) :
    let hdf := compact_memLp (derivative_smooth hf p).continuous (derivative_compact hc p)
    let hddf := compact_memLp (derivative_smooth (derivative_smooth hf p) p).continuous
      (derivative_compact (derivative_compact hc p) p)
    inner ℂ (hdf.toLp (ambientDerivative N f p)) (gradient u p) =
      - inner ℂ (hddf.toLp (ambientDerivative N (ambientDerivative N f p) p)) (scalar u) := by
  dsimp only
  have hgrad : Continuous (fun w : ContainerJet N => gradient w p) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) (some p)).continuous
  have hscalar : Continuous (fun w : ContainerJet N => scalar w) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none).continuous
  apply closure_minimal ?_ (isClosed_eq (continuous_const.inner hgrad)
    (continuous_const.inner hscalar).neg) hu
  rintro _ ⟨g, hg, _, _, _, hgm, hdgm, rfl⟩
  change inner ℂ _ ((hdgm p).toLp (ambientDerivative N g p)) = - inner ℂ _ (hgm.toLp g)
  rw [inner_toLp_functions, inner_toLp_functions]
  exact smooth_complex_ibp N (ambientDerivative N f p) g (derivative_smooth hf p)
    (derivative_compact hc p) hg p

theorem negativeLaplacian_toLp (N : ℕ) (f : Ambient N → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (negativeLaplacian_memLp hf hc).toLp (negativeLaplacian N f) =
      - ∑ p : Direction N,
        (compact_memLp (derivative_smooth (derivative_smooth hf p) p).continuous
          (derivative_compact (derivative_compact hc p) p)).toLp
            (ambientDerivative N (ambientDerivative N f p) p) := by
  apply Lp.ext
  let q (p : Direction N) : ContainerL2 N :=
    (compact_memLp (derivative_smooth (derivative_smooth hf p) p).continuous
      (derivative_compact (derivative_compact hc p) p)).toLp
        (ambientDerivative N (ambientDerivative N f p) p)
  have hcoeff := ae_all_iff.mpr fun p : Direction N =>
    (compact_memLp (derivative_smooth (derivative_smooth hf p) p).continuous
      (derivative_compact (derivative_compact hc p) p)).coeFn_toLp
  filter_upwards [(negativeLaplacian_memLp hf hc).coeFn_toLp, hcoeff,
    Lp.coeFn_neg (∑ p : Direction N, q p), Lp.coeFn_finsetSum Finset.univ q] with X hX hd hn hs
  change ((negativeLaplacian_memLp hf hc).toLp (negativeLaplacian N f)) X = (- ∑ p, q p) X
  calc
    _ = negativeLaplacian N f X := hX
    _ = - ∑ p : Direction N, q p X := by
      simp only [negativeLaplacian, Pi.neg_apply, Finset.sum_apply, q, hd]
    _ = - ((∑ p : Direction N, q p) X) := by rw [hs]; simp only [Finset.sum_apply]
    _ = _ := hn.symm

theorem smooth_kinetic_pairing (N : ℕ) (U : Set R3) (a : ℝ)
    (f : Ambient N → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hfm : MemLp f 2 (ambientLaw N))
    (hdfm : ∀ p, MemLp (ambientDerivative N f p) 2 (ambientLaw N))
    (u : ContainerJet N) (hu : u ∈ containerFormDomain N U a) :
    kineticPair (makeJet (hfm.toLp f) (fun p => (hdfm p).toLp (ambientDerivative N f p))) u =
      inner ℂ ((negativeLaplacian_memLp hf hc).toLp (negativeLaplacian N f)) (scalar u) := by
  rw [negativeLaplacian_toLp N f hf hc, inner_neg_left, sum_inner]
  change (∑ p : Direction N, inner ℂ ((hdfm p).toLp (ambientDerivative N f p)) (gradient u p)) = _
  simp_rw [derivative_form_pairing N U a f hf hc _ u hu]
  rw [Finset.sum_neg_distrib]

end SFLean.Full.W.CC01.CFK
