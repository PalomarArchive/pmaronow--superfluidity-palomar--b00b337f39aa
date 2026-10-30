module

public import SFLean.W.CC01.CFK.Resolvent
public import SFLean.W.OPW008.ScalarInjective
public import OAI.Analysis.HardSphere.Geometry.ConfigurationPath

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CC01.CFK

/-- A symmetric Euclidean multiplier with bounded first derivatives. -/
structure JetMultiplier (N : ℕ) where
  toFun : Ambient N → ℂ
  smooth : ContDiff ℝ ∞ toFun
  symmetric : ∀ (σ : Equiv.Perm (Fin N)) X, toFun (ambientPermute σ X) = toFun X
  bounded : MemLp toFun ∞ (ambientLaw N)
  derivative_bounded : ∀ p, MemLp (ambientDerivative N toFun p) ∞ (ambientLaw N)

def JetMultiplier.onScalar {N : ℕ} (f : JetMultiplier N) :
    ContainerL2 N →L[ℂ] ContainerL2 N := OAI.L2Multiplier.clm f.toFun f.bounded

def JetMultiplier.onJet {N : ℕ} (f : JetMultiplier N) :
    ContainerJet N →L[ℂ] ContainerJet N :=
  ((PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Option (Direction N) => ContainerL2 N)).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun i : Option (Direction N) => match i with
        | none => f.onScalar.comp (PiLp.proj (𝕜 := ℂ) 2 _ none)
        | some p => f.onScalar.comp (PiLp.proj (𝕜 := ℂ) 2 _ (some p)) +
          (OAI.L2Multiplier.clm _ (f.derivative_bounded p)).comp (PiLp.proj (𝕜 := ℂ) 2 _ none))

theorem multiplier_scalar {N : ℕ} (f : JetMultiplier N) (u : ContainerJet N) :
    scalar (f.onJet u) = f.onScalar (scalar u) := rfl

theorem multiplier_gradient {N : ℕ} (f : JetMultiplier N) (u : ContainerJet N)
    (p : Direction N) :
    gradient (f.onJet u) p = f.onScalar (gradient u p) +
      OAI.L2Multiplier.clm _ (f.derivative_bounded p) (scalar u) := rfl

theorem ambientDerivative_mul {N : ℕ} {f g : Ambient N → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Direction N) (X : Ambient N) :
    ambientDerivative N (f * g) p X =
      f X * ambientDerivative N g p X + ambientDerivative N f p X * g X := by
  simp only [ambientDerivative, fderiv_mul (hf.differentiable (by simp) X)
    (hg.differentiable (by simp) X), add_apply, smul_apply, smul_eq_mul]
  ring

theorem multiplier_jet {N : ℕ} (f : JetMultiplier N) (g : Ambient N → ℂ)
    (hg : ContDiff ℝ ∞ g) (hgm : MemLp g 2 (ambientLaw N))
    (hdgm : ∀ p, MemLp (ambientDerivative N g p) 2 (ambientLaw N))
    (hm : MemLp (f.toFun * g) 2 (ambientLaw N))
    (hdm : ∀ p, MemLp (ambientDerivative N (f.toFun * g) p) 2 (ambientLaw N)) :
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
      exact (ambientDerivative_mul f.smooth hg p X).symm

theorem multiplier_product_memLp {N : ℕ} (f : JetMultiplier N) (g : Ambient N → ℂ)
    (hg : ContDiff ℝ ∞ g) (hgm : MemLp g 2 (ambientLaw N))
    (hdgm : ∀ p, MemLp (ambientDerivative N g p) 2 (ambientLaw N))
    (p : Direction N) : MemLp (ambientDerivative N (f.toFun * g) p) 2 (ambientLaw N) := by
  have he : ambientDerivative N (f.toFun * g) p =
      f.toFun * ambientDerivative N g p + ambientDerivative N f.toFun p * g :=
    funext (ambientDerivative_mul f.smooth hg p)
  rw [he]
  exact (f.bounded.mul (hdgm p)).add ((f.derivative_bounded p).mul hgm)

theorem multiplier_smoothJet {N : ℕ} (f : JetMultiplier N) {U : Set R3} {a : ℝ}
    {u : ContainerJet N} (hu : u ∈ containerSmoothJets N U a) :
    f.onJet u ∈ containerSmoothJets N U a := by
  obtain ⟨g, hg, hgc, hgs, hgi, hgm, hdgm, rfl⟩ := hu
  have hm : MemLp (f.toFun * g) 2 (ambientLaw N) := f.bounded.mul hgm
  have hdm := multiplier_product_memLp f g hg hgm hdgm
  refine ⟨f.toFun * g, f.smooth.mul hg, hgc.mul_left,
    tsupport_mul_subset_right.trans hgs, ?_, hm, hdm, multiplier_jet f g hg hgm hdgm hm hdm⟩
  intro σ X
  simp only [Pi.mul_apply, f.symmetric σ X, hgi σ X]

theorem multiplier_mem_domain {N : ℕ} (f : JetMultiplier N) {U : Set R3} {a : ℝ}
    {u : ContainerJet N} (hu : u ∈ containerFormDomain N U a) :
    f.onJet u ∈ containerFormDomain N U a := by
  exact map_mem_closure f.onJet.continuous hu (fun _ h => multiplier_smoothJet f h)

theorem multiplier_mem_domain_of_support {N : ℕ} (f : JetMultiplier N)
    {U V : Set R3} {a b : ℝ} (hf : tsupport f.toFun ⊆ containerAllowed N U a)
    {u : ContainerJet N} (hu : u ∈ containerFormDomain N V b) :
    f.onJet u ∈ containerFormDomain N U a := by
  apply map_mem_closure f.onJet.continuous hu
  intro w hw
  obtain ⟨k, hk, hkc, _, hki, hkm, hdkm, rfl⟩ := hw
  have hm : MemLp (f.toFun * k) 2 (ambientLaw N) := f.bounded.mul hkm
  have hdm := multiplier_product_memLp f k hk hkm hdkm
  exact ⟨f.toFun * k, f.smooth.mul hk, hkc.mul_left,
    tsupport_mul_subset_left.trans hf,
    fun σ X => by simp only [Pi.mul_apply, f.symmetric σ X, hki σ X], hm, hdm,
    multiplier_jet f k hk hkm hdkm hm hdm⟩

end SFLean.Full.W.CC01.CFK
