module

public import SFLean.W.THW076.ProductIdentity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW076

open Thermal.Energy Thermal.Spatial

theorem derivative_exp_mul {j : ℕ} {G : Config j → ℝ} {f : Config j → ℂ}
    {X : Config j} (hG : DifferentiableAt ℝ G X) (hf : DifferentiableAt ℝ f X)
    (q : Direction j) :
    derivative j (fun Y => (Real.exp (G Y) : ℂ) * f Y) q X =
      (Real.exp (G X) : ℂ) * derivative j f q X +
        ((Real.exp (G X) * fderiv ℝ G X (Pi.single q.1 (Pi.single q.2 1)) : ℝ) : ℂ) * f X := by
  have hexp := Complex.ofRealCLM.hasFDerivAt.comp X hG.hasFDerivAt.exp
  have hd := hexp.mul hf.hasFDerivAt
  simp only [Function.comp_def, Complex.ofRealCLM_apply, Pi.mul_def] at hd
  unfold derivative
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  ring

theorem expOnJet_mem_smoothCore {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {boson : Bool} {G : Config j → ℝ} (hG : multiplierValid g j G)
    (hGs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) G) {u : Jet g j}
    (hu : u ∈ smoothCore g r j O boson) :
    expOnJet hG u ∈ smoothCore g r j O boson := by
  obtain ⟨f, hfs, hfper, hfc, hfsupp, hfsym, hf, hd, rfl⟩ := hu
  let F : Config j → ℂ := fun X => (Real.exp (G X) : ℂ)*f X
  have hFs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F :=
    (Complex.ofRealCLM.contDiff.comp hGs.exp).mul hfs
  have hFper : periodic g j F := by
    cases g with
    | container U => trivial
    | torus L =>
      intro z X
      have hGX : G (fun i c => X i c + L.val * (z i c : ℝ)) = G X :=
        Complex.ofReal_injective (hG.1 z X)
      dsimp [F]
      rw [hGX, hfper z X]
  have hFc : match g with | .torus _ => True | .container _ => HasCompactSupport F := by
    cases g with
    | torus L => trivial
    | container U => exact hfc.mul_left
  have hFsupp : tsupport F ⊆ allowed g r j O :=
    tsupport_mul_subset_right.trans hfsupp
  have hFsym : boson = true → symmetric j F := by
    intro hb π X
    dsimp [F]
    rw [hG.2.1 π X, hfsym hb π X]
  have hF : MemLp F 2 (configLaw g j) := (exp_memLp_top hG).mul hf
  have hder (q : Direction j) : derivative j F q = fun X =>
      (Real.exp (G X) : ℂ) * derivative j f q X +
        ((Real.exp (G X) * fderiv ℝ G X (Pi.single q.1 (Pi.single q.2 1)) : ℝ) : ℂ) * f X := by
    funext X
    exact derivative_exp_mul (hGs.differentiable (by simp) X)
      (hfs.differentiable (by simp) X) q
  have hDF : ∀ q, MemLp (derivative j F q) 2 (configLaw g j) := by
    intro q
    rw [hder q]
    exact ((exp_memLp_top hG).mul (hd q)).add ((exp_derivative_memLp_top hG q).mul hf)
  refine ⟨F, hFs, hFper, (by cases g <;> exact hFc), hFsupp, hFsym, hF, hDF, ?_⟩
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [expOnScalar_coe hG (hf.toLp f), hf.coeFn_toLp, hF.coeFn_toLp]
      with X h1 h2 h3
    change expOnScalar hG (hf.toLp f) X = _
    rw [h1, h2, h3]
  · funext q
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (expOnScalar hG ((hd q).toLp (derivative j f q)))
      (expDerivativeScalar hG q (hf.toLp f)),
      expOnScalar_coe hG ((hd q).toLp (derivative j f q)),
      expDerivativeScalar_coe hG q (hf.toLp f),
      (hd q).coeFn_toLp, hf.coeFn_toLp, (hDF q).coeFn_toLp] with X ha h1 h2 h3 h4 h5
    change (expOnScalar hG ((hd q).toLp (derivative j f q)) +
      expDerivativeScalar hG q (hf.toLp f)) X = _
    rw [ha, Pi.add_apply, h1, h2, h3, h4, h5, hder q]

theorem expOnJet_mem_domain_of_smooth {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {boson : Bool} {G : Config j → ℝ} (hG : multiplierValid g j G)
    (hGs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) G) {u : Jet g j}
    (hu : u ∈ formDomain g r j O boson) :
    expOnJet hG u ∈ formDomain g r j O boson := by
  apply map_mem_closure (expOnJet hG).continuous hu
  intro v hv
  exact expOnJet_mem_smoothCore hG hGs hv

theorem weak_product_of_smooth {p : Parameters} {G : Config p.N → ℝ}
    (hG : multiplierValid p.geometry p.N G)
    (hGs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) G)
    {e : ℝ} {u : Jet p.geometry p.N}
    (hu : weakEigenvector p.geometry (radius p) p.N (fun _ => 0) e u) :
    ∃ v ∈ formDomain p.geometry (radius p) p.N univ true,
      (∀ᵐ X ∂configLaw p.geometry p.N, v.1 X = (Real.exp (G X) : ℂ)*u.1 X) ∧
      Integrable (fun X => gradientSq G X * Real.exp (2*G X) * ‖u.1 X‖^2)
        (configLaw p.geometry p.N) ∧
      kinetic v = e*‖v.1‖^2 +
        ∫ X, gradientSq G X * Real.exp (2*G X) * ‖u.1 X‖^2 ∂configLaw p.geometry p.N := by
  have hfirst := expOnJet_mem_domain_of_smooth hG hGs hu.1
  exact weak_product_of_domain hG hu hfirst (expOnJet_mem_domain_of_smooth hG hGs hfirst)

end SFLean.Full.W.THW076
