module

public import SFLean.W.HFKA01.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01

/-- A Euclidean multiplier with bounded first derivatives. -/
structure JetMultiplier (ι : Type) [Fintype ι] [DecidableEq ι] where
  toFun : Euclidean ι → ℂ
  smooth : ContDiff ℝ ∞ toFun
  bounded : MemLp toFun ∞ (euclideanLaw ι)
  derivative_bounded : ∀ p, MemLp (euclideanDerivative ι toFun p) ∞ (euclideanLaw ι)

def JetMultiplier.onScalar {ι : Type} [Fintype ι] [DecidableEq ι] (f : JetMultiplier ι) :
    EuclideanL2 ι →L[ℂ] EuclideanL2 ι := OAI.L2Multiplier.clm f.toFun f.bounded

def JetMultiplier.onJet {ι : Type} [Fintype ι] [DecidableEq ι] (f : JetMultiplier ι) :
    Jet ι →L[ℂ] Jet ι :=
  ((PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Option ι => EuclideanL2 ι)).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun i : Option ι => match i with
        | none => f.onScalar.comp (PiLp.proj (𝕜 := ℂ) 2 _ none)
        | some p => f.onScalar.comp (PiLp.proj (𝕜 := ℂ) 2 _ (some p)) +
          (OAI.L2Multiplier.clm _ (f.derivative_bounded p)).comp (PiLp.proj (𝕜 := ℂ) 2 _ none))

theorem multiplier_scalar {ι : Type} [Fintype ι] [DecidableEq ι] (f : JetMultiplier ι) (u : Jet ι) :
    scalar (f.onJet u) = f.onScalar (scalar u) := rfl

theorem multiplier_gradient {ι : Type} [Fintype ι] [DecidableEq ι] (f : JetMultiplier ι) (u : Jet ι)
    (p : ι) :
    gradient (f.onJet u) p = f.onScalar (gradient u p) +
      OAI.L2Multiplier.clm _ (f.derivative_bounded p) (scalar u) := rfl

theorem euclideanDerivative_mul {ι : Type} [Fintype ι] [DecidableEq ι] {f g : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : ι) (X : Euclidean ι) :
    euclideanDerivative ι (f * g) p X =
      f X * euclideanDerivative ι g p X + euclideanDerivative ι f p X * g X := by
  simp only [euclideanDerivative, fderiv_mul (hf.differentiable (by simp) X)
    (hg.differentiable (by simp) X), add_apply, smul_apply, smul_eq_mul]
  ring

theorem multiplier_jet {ι : Type} [Fintype ι] [DecidableEq ι] (f : JetMultiplier ι) (g : Euclidean ι → ℂ)
    (hg : ContDiff ℝ ∞ g) (hgm : MemLp g 2 (euclideanLaw ι))
    (hdgm : ∀ p, MemLp (euclideanDerivative ι g p) 2 (euclideanLaw ι))
    (hm : MemLp (f.toFun * g) 2 (euclideanLaw ι))
    (hdm : ∀ p, MemLp (euclideanDerivative ι (f.toFun * g) p) 2 (euclideanLaw ι)) :
    f.onJet (makeJet (hgm.toLp g) (fun p => (hdgm p).toLp _)) =
      makeJet (hm.toLp (f.toFun * g)) (fun p => (hdm p).toLp _) := by
    apply PiLp.ext
    intro i
    cases i with
    | none =>
      apply Lp.ext
      filter_upwards [hm.coeFn_toLp, hgm.coeFn_toLp,
        OAI.L2Multiplier.coe_clm f.toFun f.bounded (hgm.toLp g)] with X h1 h2 h3
      change (OAI.L2Multiplier.clm f.toFun f.bounded (hgm.toLp g)) X = (hm.toLp _) X
      rw [h3, h2, h1]
      rfl
    | some p =>
      apply Lp.ext
      filter_upwards [(hdm p).coeFn_toLp, hgm.coeFn_toLp, (hdgm p).coeFn_toLp,
        OAI.L2Multiplier.coe_clm f.toFun f.bounded ((hdgm p).toLp _),
        OAI.L2Multiplier.coe_clm _ (f.derivative_bounded p) (hgm.toLp g),
        Lp.coeFn_add (f.onScalar ((hdgm p).toLp _))
          (OAI.L2Multiplier.clm _ (f.derivative_bounded p) (hgm.toLp g))]
        with X h1 h2 h3 h4 h5 h6
      change (f.onScalar ((hdgm p).toLp _) +
        OAI.L2Multiplier.clm _ (f.derivative_bounded p) (hgm.toLp g)) X = (hdm p).toLp _ X
      rw [h6, Pi.add_apply, JetMultiplier.onScalar, h4, h5, h1, h2, h3]
      exact (euclideanDerivative_mul f.smooth hg p X).symm

theorem multiplier_product_memLp {ι : Type} [Fintype ι] [DecidableEq ι] (f : JetMultiplier ι) (g : Euclidean ι → ℂ)
    (hg : ContDiff ℝ ∞ g) (hgm : MemLp g 2 (euclideanLaw ι))
    (hdgm : ∀ p, MemLp (euclideanDerivative ι g p) 2 (euclideanLaw ι))
    (p : ι) : MemLp (euclideanDerivative ι (f.toFun * g) p) 2 (euclideanLaw ι) := by
  have he : euclideanDerivative ι (f.toFun * g) p =
      f.toFun * euclideanDerivative ι g p + euclideanDerivative ι f.toFun p * g :=
    funext (euclideanDerivative_mul f.smooth hg p)
  rw [he]
  exact (f.bounded.mul (hdgm p)).add ((f.derivative_bounded p).mul hgm)

theorem compact_derivative_memLp_top {ι : Type} [Fintype ι] [DecidableEq ι] (f : Euclidean ι → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (p : ι) :
    MemLp (euclideanDerivative ι f p) ∞ (euclideanLaw ι) := by
  exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
    (hc.fderiv_apply ℝ (EuclideanSpace.basisFun (ι) ℝ p)) (euclideanLaw ι)

set_option maxHeartbeats 600000 in
def cutoffMultiplier {ι : Type} [Fintype ι] [DecidableEq ι] (f : Euclidean ι → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    JetMultiplier ι := by
  let F : Euclidean ι → ℂ := fun X => (f X : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  have hFc : HasCompactSupport F := hc.comp_left (g := Complex.ofReal) rfl
  have hFb : MemLp F ∞ (euclideanLaw ι) :=
    hF.continuous.memLp_top_of_hasCompactSupport hFc (euclideanLaw ι)
  have hFd : ∀ p : ι, MemLp (euclideanDerivative ι F p) ∞ (euclideanLaw ι) :=
    compact_derivative_memLp_top F hF hFc
  exact ⟨F, hF, hFb, hFd⟩


end SFLean.Full.W.HFKA01
