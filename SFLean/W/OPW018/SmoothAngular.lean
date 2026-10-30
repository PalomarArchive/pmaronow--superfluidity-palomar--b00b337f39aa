module

public import SFLean.W.OPW018.AngularSupport
public import SFLean.W.OPW018.Rotating
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators
open SFLean.Full.Operators

namespace SFLean.Full.W.OPW018

theorem coefficient_line_constant {N : ℕ} (n center : R3) (p : Direction N)
    (X : Ambient N) (t : ℝ) :
    cross3 n (position (X + t • EuclideanSpace.basisFun (Direction N) ℝ p) p.1 - center) p.2 =
      cross3 n (position X p.1 - center) p.2 := by
  rcases p with ⟨j, c⟩
  fin_cases c <;> simp [cross3, cross_apply, position, EuclideanSpace.basisFun_apply]

theorem weighted_line_derivative {N : ℕ} (f : Ambient N → ℂ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (n center : R3) (p : Direction N) (X : Ambient N) :
    HasLineDerivAt ℝ (fun Y => ((cross3 n (position Y p.1 - center) p.2 : ℝ) : ℂ) * star (f Y))
      (((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) * star (ambientDerivative N f p X))
      X (EuclideanSpace.basisFun (Direction N) ℝ p) := by
  change HasDerivAt (fun t : ℝ =>
    ((cross3 n (position (X + t • EuclideanSpace.basisFun (Direction N) ℝ p) p.1 - center) p.2 : ℝ) : ℂ) *
      star (f (X + t • EuclideanSpace.basisFun (Direction N) ℝ p))) _ 0
  simp only [coefficient_line_constant]
  exact (((hf.differentiable (by simp)) X).hasFDerivAt.hasLineDerivAt _).star.const_mul _

theorem continuous_ambientDerivative {N : ℕ} (f : Ambient N → ℂ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (p : Direction N) :
    Continuous (ambientDerivative N f p) :=
  (hf.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

theorem smooth_component_symmetry {N : ℕ} (n center : R3) (p : Direction N)
    (f g : Ambient N → ℂ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) :
    (∫ X, star (f X) * ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) *
      (-Complex.I * ambientDerivative N g p X) ∂ambientLaw N) =
    star (∫ X, star (g X) * ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) *
      (-Complex.I * ambientDerivative N f p X) ∂ambientLaw N) := by
  let : (ambientLaw N).IsAddHaarMeasure := by unfold ambientLaw; infer_instance
  let c : Ambient N → ℂ := fun X => ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ)
  have hc : Continuous c := continuous_angular_coefficient n center p
  have hdf := continuous_ambientDerivative f hf p
  have hdg := continuous_ambientDerivative g hg p
  have hdgc : HasCompactSupport (ambientDerivative N g p) := hgc.fderiv_apply ℝ _
  have h1 : Integrable (fun X => (c X * star (ambientDerivative N f p X)) * g X)
      (ambientLaw N) :=
    ((hc.mul hdf.star).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have h2 : Integrable (fun X => (c X * star (f X)) * ambientDerivative N g p X)
      (ambientLaw N) :=
    ((hc.mul hf.continuous.star).mul hdg).integrable_of_hasCompactSupport hdgc.mul_left
  have h3 : Integrable (fun X => (c X * star (f X)) * g X) (ambientLaw N) :=
    ((hc.mul hf.continuous.star).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hparts := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) h1 h2 h3
    (fun X _ => weighted_line_derivative f hf n center p X)
    (fun X _ => ((hg.differentiable (by simp)) X).hasFDerivAt.hasLineDerivAt
      (EuclideanSpace.basisFun (Direction N) ℝ p))
  change (∫ X, c X * star (f X) * ambientDerivative N g p X ∂ambientLaw N) =
    -(∫ X, c X * star (ambientDerivative N f p X) * g X ∂ambientLaw N) at hparts
  calc
    _ = -Complex.I * ∫ X, c X * star (f X) * ambientDerivative N g p X ∂ambientLaw N := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun X => by dsimp [c]; ring
    _ = Complex.I * ∫ X, c X * star (ambientDerivative N f p X) * g X ∂ambientLaw N := by
      rw [hparts]
      ring
    _ = _ := by
      rw [← integral_const_mul, Complex.star_def, ← integral_conj]
      apply integral_congr_ae
      filter_upwards [] with X
      dsimp [c]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        starRingEnd_self_apply]
      ring

theorem smooth_component_integrable {N : ℕ} (n center : R3) (p : Direction N)
    (f g : Ambient N → ℂ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) :
    Integrable (fun X => star (f X) *
      ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) *
        (-Complex.I * ambientDerivative N g p X)) (ambientLaw N) := by
  let : (ambientLaw N).IsAddHaarMeasure := by unfold ambientLaw; infer_instance
  have hdg := continuous_ambientDerivative g hg p
  have hdgc : HasCompactSupport (ambientDerivative N g p) := hgc.fderiv_apply ℝ _
  exact ((hf.continuous.star.mul (continuous_angular_coefficient n center p)).mul
    (continuous_const.mul hdg)).integrable_of_hasCompactSupport
      (hdgc.mul_left.mul_left)

theorem angularPair_smooth_eq {N : ℕ} (n center : R3) (f g : Ambient N → ℂ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g)
    (hfl : MemLp f 2 (ambientLaw N)) (hgl : MemLp g 2 (ambientLaw N))
    (hfg : ∀ p, MemLp (ambientDerivative N f p) 2 (ambientLaw N))
    (hgg : ∀ p, MemLp (ambientDerivative N g p) 2 (ambientLaw N)) :
    angularPair n center (makeJet (hfl.toLp f) (fun p => (hfg p).toLp _))
      (makeJet (hgl.toLp g) (fun p => (hgg p).toLp _)) =
      ∑ p : Direction N, ∫ X, star (f X) *
        ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) *
          (-Complex.I * ambientDerivative N g p X) ∂ambientLaw N := by
  have hder : ∀ᵐ X ∂ambientLaw N, ∀ p : Direction N,
      (hgg p).toLp (ambientDerivative N g p) X = ambientDerivative N g p X := by
    rw [ae_all_iff]
    intro p
    exact (hgg p).coeFn_toLp
  rw [angularPair_eq_integral]
  calc
    _ = ∫ X, ∑ p : Direction N, star (f X) *
        ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) *
          (-Complex.I * ambientDerivative N g p X) ∂ambientLaw N := by
      apply integral_congr_ae
      filter_upwards [hfl.coeFn_toLp, hder] with X hX hdX
      simp only [angularIntegrand, scalar, gradient, makeJet, WithLp.ofLp_toLp,
        Option.elim_none, Option.elim_some, hX, hdX, Finset.mul_sum, mul_assoc]
    _ = _ := integral_finsetSum _ fun p _ => smooth_component_integrable n center p f g hf hg hgc

theorem angularPair_test_symmetry {N : ℕ} {U : Set R3} {a : ℝ}
    (n center : R3) (u v : ContainerJet N)
    (hu : u ∈ containerSmoothJets N U a) (hv : v ∈ containerSmoothJets N U a) :
    angularPair n center u v = star (angularPair n center v u) := by
  obtain ⟨f, hf, hfc, _, _, hfl, hfg, rfl⟩ := hu
  obtain ⟨g, hg, hgc, _, _, hgl, hgg, rfl⟩ := hv
  rw [angularPair_smooth_eq n center f g hf hg hgc hfl hgl hfg hgg,
    angularPair_smooth_eq n center g f hg hf hfc hgl hfl hgg hfg]
  simp only [star_sum]
  exact Finset.sum_congr rfl fun p _ => smooth_component_symmetry n center p f g hf hg hgc

end SFLean.Full.W.OPW018
