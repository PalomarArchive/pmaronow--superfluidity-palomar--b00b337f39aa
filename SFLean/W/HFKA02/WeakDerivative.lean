module

public import SFLean.W.HFKA02.Core

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA02

open SFLean.Full.Contrib.BHYP SFLean.Full.Operators
open SFLean.Full.Operators.Fix.Reuse.OPW008

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem weak_derivative (G : Set (Euclidean ι))
    (u : Jet ι) (hu : u ∈ euclideanFormDomain ι G)
    (i : ι) (g : Euclidean ι → ℝ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun x => g x • gradient u i x) (euclideanLaw ι) ∧
    Integrable (fun x => fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ i) •
      scalar u x) (euclideanLaw ι) ∧
    (∫ x, g x • gradient u i x ∂euclideanLaw ι) =
      - ∫ x, fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ i) •
          scalar u x ∂euclideanLaw ι := by
  let μ := (EuclideanSpace.basisFun ι ℝ).toBasis.addHaar
  let v := EuclideanSpace.basisFun ι ℝ i
  have hgm : MemLp (fun x => (g x : ℂ)) 2 (euclideanLaw ι) := by
    change MemLp _ _ μ
    exact (Complex.continuous_ofReal.comp hg.continuous).memLp_of_hasCompactSupport
      (hc.comp_left rfl)
  have hdm : MemLp (fun x => (fderiv ℝ g x v : ℂ)) 2 (euclideanLaw ι) := by
    change MemLp _ _ μ
    exact (Complex.continuous_ofReal.comp
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).memLp_of_hasCompactSupport
        ((hc.fderiv_apply ℝ v).comp_left rfl)
  refine ⟨integrable_real_test (euclideanLaw ι) g hgm (gradient u i),
    integrable_real_test (euclideanLaw ι) (fun x => fderiv ℝ g x v) hdm (scalar u), ?_⟩
  have hgrad : Continuous (fun w : Jet ι => gradient w i) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => EuclideanL2 ι) (some i)).continuous
  have hscalar : Continuous (fun w : Jet ι => scalar w) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => EuclideanL2 ι) none).continuous
  have hclosed : IsClosed {w : Jet ι |
      inner ℂ (hgm.toLp (fun x => (g x : ℂ))) (gradient w i) =
        -inner ℂ (hdm.toLp (fun x => (fderiv ℝ g x v : ℂ))) (scalar w)} :=
    isClosed_eq (continuous_const.inner hgrad) (continuous_const.inner hscalar).neg
  have hw : inner ℂ (hgm.toLp (fun x => (g x : ℂ))) (gradient u i) =
      -inner ℂ (hdm.toLp (fun x => (fderiv ℝ g x v : ℂ))) (scalar u) := by
    apply closure_minimal ?_ hclosed hu
    rintro _ ⟨f, hf, _, _, hfm, hdf, rfl⟩
    change inner ℂ (hgm.toLp (fun x => (g x : ℂ)))
        ((hdf i).toLp (euclideanDerivative ι f i)) =
      -inner ℂ (hdm.toLp (fun x => (fderiv ℝ g x v : ℂ))) (hfm.toLp f)
    rw [inner_real_test_toLp, inner_real_test_toLp]
    exact smooth_directional_integration_by_parts μ f hf g hg hc v
  simpa only [inner_real_test] using hw

theorem scalar_injective (G : Set (Euclidean ι)) :
    Set.InjOn scalar (euclideanFormDomain ι G) := by
  intro u hu v hv he
  have hgrad : ∀ i, gradient u i = gradient v i := by
    intro i
    apply lp_eq_of_test_integrals ((EuclideanSpace.basisFun ι ℝ).toBasis.addHaar)
    intro g hg hc
    change (∫ x, g x • gradient u i x ∂euclideanLaw ι) =
      ∫ x, g x • gradient v i x ∂euclideanLaw ι
    rw [(weak_derivative G u hu i g hg hc).2.2,
      (weak_derivative G v hv i g hg hc).2.2, he]
  apply PiLp.ext
  intro i
  cases i with
  | none => exact he
  | some i => exact hgrad i

theorem formEmbedding_injective (G : Set (Euclidean ι)) :
    Function.Injective (formEmbedding G) := by
  intro u v he
  apply Subtype.ext
  exact scalar_injective G u.property v.property (congrArg Subtype.val he)

end SFLean.Full.W.HFKA02
