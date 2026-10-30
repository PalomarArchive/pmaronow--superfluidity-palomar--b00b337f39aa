module

public import SFLean.W.HFKA02.Support
public import SFLean.Full.Operators.Fix.Reuse.OPW008.ScalarInjective

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP
open scoped ENNReal Topology BigOperators ComplexConjugate ContDiff

namespace SFLean.Full.W.UFK25S

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem derivative_smooth {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (p : ι) :
    ContDiff ℝ ∞ (euclideanDerivative ι f p) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem derivative_compact {f : Euclidean ι → ℂ}
    (hf : HasCompactSupport f) (p : ι) :
    HasCompactSupport (euclideanDerivative ι f p) :=
  hf.fderiv_apply ℝ (EuclideanSpace.basisFun (ι) ℝ p)

theorem compact_memLp {f : Euclidean ι → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) : MemLp f 2 (euclideanLaw ι) := by
  change MemLp _ _ (EuclideanSpace.basisFun (ι) ℝ).toBasis.addHaar
  exact hf.memLp_of_hasCompactSupport hc

def negativeLaplacian (ι : Type) [Fintype ι] [DecidableEq ι] (f : Euclidean ι → ℂ) : Euclidean ι → ℂ :=
  - ∑ p : ι, euclideanDerivative ι (euclideanDerivative ι f p) p

theorem negativeLaplacian_smooth {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (negativeLaplacian ι f) := by
  convert (ContDiff.sum (s := Finset.univ) fun p _ =>
    derivative_smooth (derivative_smooth hf p) p).neg using 1
  funext X
  simp only [negativeLaplacian, Pi.neg_apply, Finset.sum_apply]

theorem negativeLaplacian_compact {f : Euclidean ι → ℂ}
    (hc : HasCompactSupport f) : HasCompactSupport (negativeLaplacian ι f) :=
  (HasCompactSupport.finset_sum fun p _ => derivative_compact (derivative_compact hc p) p).neg

theorem negativeLaplacian_memLp {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (negativeLaplacian ι f) 2 (euclideanLaw ι) :=
  compact_memLp (negativeLaplacian_smooth hf).continuous (negativeLaplacian_compact hc)

theorem inner_toLp_functions {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [hx, hy, RCLike.inner_apply, mul_comm]

theorem smooth_complex_ibp (ι : Type) [Fintype ι] [DecidableEq ι] (f g : Euclidean ι → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g)
    (p : ι) :
    (∫ X, conj (f X) * euclideanDerivative ι g p X ∂euclideanLaw ι) =
      - ∫ X, conj (euclideanDerivative ι f p X) * g X ∂euclideanLaw ι := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hfc : HasCompactSupport (fun X => conj (f X)) := hc.comp_left (by simp)
  have hdc : HasCompactSupport (fun X => conj (euclideanDerivative ι f p X)) :=
    (derivative_compact hc p).comp_left (by simp)
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := B)
    (((derivative_smooth hf p).continuous.star.mul hg.continuous).integrable_of_hasCompactSupport
      hdc.mul_right)
    ((hf.continuous.star.mul (derivative_smooth hg p).continuous).integrable_of_hasCompactSupport
      hfc.mul_right)
    ((hf.continuous.star.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right)
    (fun X _ => hf.differentiable (by simp) X)
    (fun X _ => hg.differentiable (by simp) X)

theorem derivative_form_pairing (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι))
    (f : Euclidean ι → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (p : ι) (u : HFKA02.Jet ι) (hu : u ∈ euclideanFormDomain ι G) :
    let hdf := compact_memLp (derivative_smooth hf p).continuous (derivative_compact hc p)
    let hddf := compact_memLp (derivative_smooth (derivative_smooth hf p) p).continuous
      (derivative_compact (derivative_compact hc p) p)
    inner ℂ (hdf.toLp (euclideanDerivative ι f p)) (gradient u p) =
      - inner ℂ (hddf.toLp (euclideanDerivative ι (euclideanDerivative ι f p) p)) (scalar u) := by
  dsimp only
  have hgrad : Continuous (fun w : HFKA02.Jet ι => gradient w p) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (ι) => EuclideanL2 ι) (some p)).continuous
  have hscalar : Continuous (fun w : HFKA02.Jet ι => scalar w) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (ι) => EuclideanL2 ι) none).continuous
  apply closure_minimal ?_ (isClosed_eq (continuous_const.inner hgrad)
    (continuous_const.inner hscalar).neg) hu
  rintro _ ⟨g, hg, _, _, hgm, hdgm, rfl⟩
  change inner ℂ _ ((hdgm p).toLp (euclideanDerivative ι g p)) = - inner ℂ _ (hgm.toLp g)
  rw [inner_toLp_functions, inner_toLp_functions]
  exact smooth_complex_ibp ι (euclideanDerivative ι f p) g (derivative_smooth hf p)
    (derivative_compact hc p) hg p

theorem negativeLaplacian_toLp (ι : Type) [Fintype ι] [DecidableEq ι] (f : Euclidean ι → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (negativeLaplacian_memLp hf hc).toLp (negativeLaplacian ι f) =
      - ∑ p : ι,
        (compact_memLp (derivative_smooth (derivative_smooth hf p) p).continuous
          (derivative_compact (derivative_compact hc p) p)).toLp
            (euclideanDerivative ι (euclideanDerivative ι f p) p) := by
  apply Lp.ext
  let q (p : ι) : EuclideanL2 ι :=
    (compact_memLp (derivative_smooth (derivative_smooth hf p) p).continuous
      (derivative_compact (derivative_compact hc p) p)).toLp
        (euclideanDerivative ι (euclideanDerivative ι f p) p)
  have hcoeff := ae_all_iff.mpr fun p : ι =>
    (compact_memLp (derivative_smooth (derivative_smooth hf p) p).continuous
      (derivative_compact (derivative_compact hc p) p)).coeFn_toLp
  filter_upwards [(negativeLaplacian_memLp hf hc).coeFn_toLp, hcoeff,
    Lp.coeFn_neg (∑ p : ι, q p), Lp.coeFn_finsetSum Finset.univ q] with X hX hd hn hs
  change ((negativeLaplacian_memLp hf hc).toLp (negativeLaplacian ι f)) X = (- ∑ p, q p) X
  calc
    _ = negativeLaplacian ι f X := hX
    _ = - ∑ p : ι, q p X := by
      simp only [negativeLaplacian, Pi.neg_apply, Finset.sum_apply, q, hd]
    _ = - ((∑ p : ι, q p) X) := by rw [hs]; simp only [Finset.sum_apply]
    _ = _ := hn.symm

theorem smooth_kinetic_pairing (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι))
    (f : Euclidean ι → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hfm : MemLp f 2 (euclideanLaw ι))
    (hdfm : ∀ p, MemLp (euclideanDerivative ι f p) 2 (euclideanLaw ι))
    (u : HFKA02.Jet ι) (hu : u ∈ euclideanFormDomain ι G) :
    kineticPair (makeJet (hfm.toLp f) (fun p => (hdfm p).toLp (euclideanDerivative ι f p))) u =
      inner ℂ ((negativeLaplacian_memLp hf hc).toLp (negativeLaplacian ι f)) (scalar u) := by
  rw [negativeLaplacian_toLp ι f hf hc, inner_neg_left, sum_inner]
  change (∑ p : ι, inner ℂ ((hdfm p).toLp (euclideanDerivative ι f p)) (gradient u p)) = _
  simp_rw [derivative_form_pairing ι G f hf hc _ u hu]
  rw [Finset.sum_neg_distrib]

end SFLean.Full.W.UFK25S
