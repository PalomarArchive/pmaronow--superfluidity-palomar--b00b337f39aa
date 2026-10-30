module

public import SFLean.W.DEDUP07.Basic
public import SFLean.W.THW007.Core
public import SFLean.W.THW021.ScalarInjectivity

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP07
open SFLean.Full.Thermal.Energy

def imaginaryCLM : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM

theorem imaginaryCLM_apply (z : ℂ) : imaginaryCLM z = (z.im : ℂ) := rfl

def imaginaryJet (g : Geometry) (n : ℕ) : Jet g n →L[ℝ] Jet g n :=
  ((imaginaryCLM.compLpL 2 (configLaw g n)).comp (.fst ℝ _ _)).prod
    (.pi fun p => (imaginaryCLM.compLpL 2 (configLaw g n)).comp
      ((ContinuousLinearMap.proj p).comp (.snd ℝ _ _)))

theorem imaginaryJet_scalar_ae {g : Geometry} {n : ℕ} (u : Jet g n) :
    (imaginaryJet g n u).1 =ᵐ[configLaw g n] fun X => (u.1 X).im :=
  imaginaryCLM.coeFn_compLpL u.1

theorem imaginaryJet_gradient_ae {g : Geometry} {n : ℕ} (u : Jet g n) (p : Direction n) :
    (imaginaryJet g n u).2 p =ᵐ[configLaw g n] fun X => ((u.2 p X).im : ℂ) :=
  imaginaryCLM.coeFn_compLpL (u.2 p)

theorem derivative_imaginary {n : ℕ} {f : Config n → ℂ} (hf : ContDiff ℝ ∞ f)
    (p : Direction n) :
    derivative n (imaginaryCLM ∘ f) p = imaginaryCLM ∘ derivative n f p := by
  funext X
  rw [derivative, fderiv_comp X imaginaryCLM.differentiableAt
    (hf.differentiable (by simp) X), imaginaryCLM.fderiv]
  rfl

theorem imaginaryJet_mem_core {g : Geometry} {n : ℕ} {r : ℝ} {u : Jet g n}
    (hu : u ∈ smoothCore g r n univ false) :
    imaginaryJet g n u ∈ smoothCore g r n univ false := by
  obtain ⟨f, hs, hp, hc, hsupp, _, hf, hd, rfl⟩ := hu
  have hnew : MemLp (imaginaryCLM ∘ f) 2 (configLaw g n) :=
    imaginaryCLM.comp_memLp' hf
  have hder (p) : MemLp (derivative n (imaginaryCLM ∘ f) p) 2 (configLaw g n) := by
    rw [derivative_imaginary hs]
    exact imaginaryCLM.comp_memLp' (hd p)
  refine ⟨imaginaryCLM ∘ f, imaginaryCLM.contDiff.comp hs, ?_, ?_,
    (tsupport_comp_subset (map_zero imaginaryCLM) f).trans hsupp, by simp,
    hnew, hder, ?_⟩
  · cases g with
    | container U => trivial
    | torus L => intro z X; simp only [Function.comp_apply, hp z X]
  · cases g with
    | torus L => trivial
    | container U => exact hc.comp_left (map_zero imaginaryCLM)
  · apply Prod.ext
    · apply Lp.ext
      filter_upwards [imaginaryJet_scalar_ae (hf.toLp f, fun p =>
        (hd p).toLp (derivative n f p)), hf.coeFn_toLp, hnew.coeFn_toLp] with X h1 h2 h3
      exact h1.trans (by rw [h2, h3]; rfl)
    · funext p
      apply Lp.ext
      filter_upwards [imaginaryJet_gradient_ae (hf.toLp f, fun p =>
        (hd p).toLp (derivative n f p)) p, (hd p).coeFn_toLp, (hder p).coeFn_toLp]
        with X h1 h2 h3
      exact h1.trans (by rw [h2, h3, derivative_imaginary hs]; rfl)

theorem imaginaryJet_mem_domain {g : Geometry} {n : ℕ} {r : ℝ} {u : Jet g n}
    (hu : u ∈ formDomain g r n univ false) :
    imaginaryJet g n u ∈ formDomain g r n univ false := by
  apply (formDomain_closed g r n univ false).preimage
    (imaginaryJet g n).continuous |>.closure_subset_iff.mpr ?_ hu
  exact fun v hv => subset_closure (imaginaryJet_mem_core hv)

theorem real_scalar_real_gradient {g : Geometry} {n : ℕ} {r : ℝ} {u : Jet g n}
    (hu : u ∈ formDomain g r n univ false)
    (hre : ∀ᵐ X ∂configLaw g n, (u.1 X).im = 0) (p : Direction n) :
    ∀ᵐ X ∂configLaw g n, (u.2 p X).im = 0 := by
  have hzero : (imaginaryJet g n u).1 = 0 := by
    apply Lp.ext
    filter_upwards [imaginaryJet_scalar_ae u, hre, Lp.coeFn_zero ℂ 2 (configLaw g n)]
      with X h1 h2 h3
    rw [h1, h2, Complex.ofReal_zero, h3]
    rfl
  have hgrad := SFLean.Full.W.THW021.form_derivative_zero_of_scalar_zero
    g r n univ false (imaginaryJet g n u) (imaginaryJet_mem_domain hu) hzero
  have hp : (imaginaryJet g n u).2 p = 0 := congrFun hgrad p
  filter_upwards [imaginaryJet_gradient_ae u p, Lp.coeFn_zero ℂ 2 (configLaw g n)]
    with X h1 h2
  rw [hp, h2] at h1
  exact Complex.ofReal_eq_zero.mp h1.symm

theorem real_rank_one_current {g : Geometry} {n : ℕ} {r : ℝ} {u : Jet g n}
    (hu : u ∈ formDomain g r n univ false) (z : ℂ) (a : Config n → ℝ)
    (hscalar : u.1 =ᵐ[configLaw g n] fun X => z*(a X : ℂ)) (p : Direction n) :
    ∀ᵐ X ∂configLaw g n, (inner ℂ (u.2 p X) (u.1 X)).im = 0 := by
  have hsmul : star z • u ∈ formDomain g r n univ false :=
    (SFLean.Full.W.THW007.coreSubmodule g r n univ false).topologicalClosure.smul_mem
      (star z) hu
  have hreal : ∀ᵐ X ∂configLaw g n, ((star z • u).1 X).im = 0 := by
    filter_upwards [Lp.coeFn_smul (star z) u.1, hscalar] with X h1 h2
    change ((star z • u.1) X).im = 0
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    simp [Complex.mul_re, Complex.mul_im]; ring
  have hder := real_scalar_real_gradient hsmul hreal p
  filter_upwards [hder, Lp.coeFn_smul (star z) (u.2 p), hscalar] with X h1 h2 h3
  change ((star z • u.2 p) X).im = 0 at h1
  rw [h2, Pi.smul_apply, smul_eq_mul] at h1
  rw [h3, RCLike.inner_apply]
  simp only [Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] at h1 ⊢
  linear_combination -(a X)*h1

end SFLean.Full.W.DEDUP07
