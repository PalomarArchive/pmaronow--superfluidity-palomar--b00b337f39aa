module

public import SFLean.Full.Magnetic.SpectralNodes
public import SFLean.Full.Operators.Easy
public import OAI.Analysis.HardSphere.Geometry.HeatScalar

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped Topology

namespace SFLean.Full.W.MGX118

open SFLean.Full

theorem selectedEigenfamily (heigen : Magnetic.N19EigenfamilyStatement)
    (p : Magnetic.Problem) (hp : Magnetic.Valid p) (hne : p.domain.Nonempty)
    (hpi : Magnetic.PermutationInvariant p) :
    Operators.IsMinmaxEigenfamily (Magnetic.symFormDomain p)
      (fun v => (Magnetic.magneticPair p v v).re) (Magnetic.magneticPair p)
      (Operators.spectralJets (Magnetic.symFormDomain p)
        (fun v => (Magnetic.magneticPair p v v).re) (Magnetic.magneticPair p)) :=
  Operators.spectralJets_spec _ _ _ (heigen p hp hne hpi)

theorem symFormDomain_subset_formDomain (p : Magnetic.Problem) :
    Magnetic.symFormDomain p ⊆ Magnetic.formDomain p := by
  apply closure_mono
  rintro u ⟨f, hf, _, hLp, hgrad, rfl⟩
  refine ⟨f, hf.1, hf.2.1, hf.2.2, hLp, hgrad, ?_⟩
  simp only [Magnetic.testJet, Magnetic.toL2, dite_eq_left hLp]
  congr 1
  funext d
  exact dite_eq_left (hgrad d)

theorem heatScalar_at_inverse (t E c : ℝ) (ht : 0 < t)
    (hden : 0 < E + c + 1) :
    Real.exp (c * t) * Magnetic.heatScalar t (E + c + 1)⁻¹ =
      Real.exp (-t * E) := by
  rw [show Magnetic.heatScalar = OAI.HardSphere.heatScalar from rfl,
    OAI.HardSphere.heatScalar_of_pos ht (inv_pos.mpr hden),
    div_inv_eq_mul, ← Real.exp_add]
  congr 1
  ring

theorem formHeat_eigenvector (p : Magnetic.Problem) (t E : ℝ)
    (ht : 0 < t) (hden : 0 < E + Magnetic.shift p + 1)
    (hs : IsSelfAdjoint (Magnetic.resolvent p)) (f : Magnetic.Hilbert p)
    (he : Magnetic.resolvent p f = (E + Magnetic.shift p + 1)⁻¹ • f) :
    Magnetic.formHeat p t f = (Real.exp (-t * E) : ℂ) • f := by
  have hc : ContDiff ℝ 1 (Magnetic.heatScalar t) :=
    OAI.HardSphere.heatScalar_smooth t
  have hd : DifferentiableAt ℝ (Magnetic.heatScalar t) (E + Magnetic.shift p + 1)⁻¹ :=
    (hc.differentiable (by norm_num)).differentiableAt
  have hcalc : Magnetic.realCfc (Magnetic.heatScalar t) (Magnetic.resolvent p) f =
      Magnetic.heatScalar t (E + Magnetic.shift p + 1)⁻¹ • f := by
    unfold Magnetic.realCfc
    exact OAI.HardSphere.cfc_eigen_apply _ hs _ hc.continuous _ hd f he
  rw [Magnetic.formHeat, smul_apply, hcalc]
  rw [← IsScalarTower.algebraMap_smul ℂ
    (Magnetic.heatScalar t (E + Magnetic.shift p + 1)⁻¹) f, smul_smul]
  change ((Real.exp (Magnetic.shift p * t) : ℂ) *
    (Magnetic.heatScalar t (E + Magnetic.shift p + 1)⁻¹ : ℂ)) • f = _
  rw [← Complex.ofReal_mul, heatScalar_at_inverse t E (Magnetic.shift p) ht hden]

theorem resolvent_eigenvector (p : Magnetic.Problem)
    (hR : Magnetic.ResolventSpec p (Magnetic.resolvent p))
    (u : Magnetic.Jet p) (hu : u ∈ Magnetic.formDomain p) (hn : ‖Operators.scalar u‖ = 1)
    (E : ℝ)
    (hleft : ∀ v ∈ Magnetic.formDomain p,
      Magnetic.shiftedPair p u v =
        ((E + Magnetic.shift p + 1 : ℝ) : ℂ) *
          inner ℂ (Operators.scalar u) (Operators.scalar v)) :
    0 < E + Magnetic.shift p + 1 ∧
      Magnetic.resolvent p (Operators.scalar u) =
        (E + Magnetic.shift p + 1)⁻¹ • Operators.scalar u := by
  let a := E + Magnetic.shift p + 1
  have hmul : (a : ℂ) • Magnetic.resolvent p (Operators.scalar u) = Operators.scalar u := by
    apply ext_inner_right ℂ
    intro g
    obtain ⟨v, hv, hsv, hweak⟩ := hR.2.2 g
    have heq := hweak u hu
    rw [hleft v hv, hsv] at heq
    rw [inner_smul_left, show (starRingEnd ℂ) (a : ℂ) = (a : ℂ) by simp,
      hR.1.inner_left_eq_inner_right (Operators.scalar u) g]
    exact heq
  have hin : a * (inner ℂ (Operators.scalar u)
      (Magnetic.resolvent p (Operators.scalar u))).re = 1 := by
    have h := congrArg (fun v => inner ℂ (Operators.scalar u) v) hmul
    rw [inner_smul_right] at h
    have hre := congrArg Complex.re h
    simpa [inner_self_eq_norm_sq_to_K, hn] using hre
  have hden : 0 < a := by
    have hpos := hR.1.re_inner_nonneg_right (Operators.scalar u)
    change 0 ≤ (inner ℂ (Operators.scalar u)
      (Magnetic.resolvent p (Operators.scalar u))).re at hpos
    nlinarith
  refine ⟨hden, ?_⟩
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
  have heq := congrArg (fun v => (a : ℂ)⁻¹ • v) hmul
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at heq
  rw [← IsScalarTower.algebraMap_smul ℂ (E + Magnetic.shift p + 1)⁻¹ (Operators.scalar u)]
  change Magnetic.resolvent p (Operators.scalar u) = ((a⁻¹ : ℝ) : ℂ) • Operators.scalar u
  simpa only [Complex.ofReal_inv] using heq

theorem magneticIntegrand_symm (p : Magnetic.Problem) (v u : Magnetic.Jet p)
    (X : Magnetic.State p) :
    Magnetic.magneticIntegrand p v u X = star (Magnetic.magneticIntegrand p u v X) := by
  simp only [Magnetic.magneticIntegrand, star_add, star_sum, star_mul, star_star]
  rw [show star (p.potential X : ℂ) = (p.potential X : ℂ) by simp]
  ring

theorem magneticPair_symm (p : Magnetic.Problem) (v u : Magnetic.Jet p) :
    Magnetic.magneticPair p v u = star (Magnetic.magneticPair p u v) := by
  unfold Magnetic.magneticPair
  rw [show star (∫ X, Magnetic.magneticIntegrand p u v X ∂Operators.torusLaw p.N p.M) =
    (starRingEnd ℂ) (∫ X, Magnetic.magneticIntegrand p u v X ∂Operators.torusLaw p.N p.M)
      from rfl, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ (magneticIntegrand_symm p v u))

theorem shiftedPair_left_eigen (p : Magnetic.Problem) (D : Set (Magnetic.Jet p))
    (u : Magnetic.Jet p) (E : ℝ)
    (he : ∀ v ∈ D, Magnetic.magneticPair p v u =
      (E : ℂ) * inner ℂ (Operators.scalar v) (Operators.scalar u)) :
    ∀ v ∈ D, Magnetic.shiftedPair p u v =
      ((E + Magnetic.shift p + 1 : ℝ) : ℂ) *
        inner ℂ (Operators.scalar u) (Operators.scalar v) := by
  intro v hv
  rw [Magnetic.shiftedPair, magneticPair_symm p u v, he v hv]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, inner_conj_symm,
    Complex.ofReal_add, Complex.ofReal_one]
  ring

theorem symKernelSpec_unique (p : Magnetic.Problem) (β : Magnetic.Duration)
    (A B : Magnetic.Hilbert p →L[ℂ] Magnetic.Hilbert p)
    (hA : Magnetic.symKernelSpec p β A) (hB : Magnetic.symKernelSpec p β B) : A = B := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(hA f).2, (hB f).2] with X hX hY
  exact hX.trans hY.symm

theorem bose_apply_eq_transition (p : Magnetic.Problem) (β : Magnetic.Duration)
    (hspec : Magnetic.symKernelSpec p β (Magnetic.boseTransition p β))
    (f : Magnetic.Hilbert p)
    (hkernel : ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      Magnetic.transition p β.val f X =
        ∫ Y in p.domain, Magnetic.symKernel p β X Y * f Y ∂Operators.torusLaw p.N p.M) :
    Magnetic.boseTransition p β f = Magnetic.transition p β.val f := by
  apply Lp.ext
  filter_upwards [(hspec f).2, hkernel] with X hX hY
  exact hX.trans hY.symm

theorem bose_eigenvector_action (hfk : Magnetic.MagneticFKStatement)
    (p : Magnetic.Problem) (hp : Magnetic.Valid p) (β : Magnetic.Duration)
    (hspec : Magnetic.symKernelSpec p β (Magnetic.boseTransition p β))
    (hR : Magnetic.ResolventSpec p (Magnetic.resolvent p))
    (u : Magnetic.Jet p) (hu : u ∈ Magnetic.formDomain p) (hn : ‖Operators.scalar u‖ = 1)
    (E : ℝ)
    (hleft : ∀ v ∈ Magnetic.formDomain p,
      Magnetic.shiftedPair p u v =
        ((E + Magnetic.shift p + 1 : ℝ) : ℂ) *
          inner ℂ (Operators.scalar u) (Operators.scalar v))
    (hkernel : ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      Magnetic.transition p β.val (Operators.scalar u) X =
        ∫ Y in p.domain, Magnetic.symKernel p β X Y * Operators.scalar u Y
          ∂Operators.torusLaw p.N p.M) :
    Magnetic.boseTransition p β (Operators.scalar u) =
      (Real.exp (-β.val * E) : ℂ) • Operators.scalar u := by
  obtain ⟨hden, he⟩ := resolvent_eigenvector p hR u hu hn E hleft
  rw [bose_apply_eq_transition p β hspec _ hkernel, hfk p hp β.val β.property]
  exact formHeat_eigenvector p β.val E β.property hden hR.1.isSelfAdjoint _ he

theorem selected_bose_action_of_identifications (hfk : Magnetic.MagneticFKStatement)
    (heigen : Magnetic.N19EigenfamilyStatement) (p : Magnetic.Problem)
    (hp : Magnetic.Valid p) (hne : p.domain.Nonempty) (hpi : Magnetic.PermutationInvariant p)
    (β : Magnetic.Duration)
    (hspec : Magnetic.symKernelSpec p β (Magnetic.boseTransition p β))
    (hR : Magnetic.ResolventSpec p (Magnetic.resolvent p)) (k : ℕ) :
    let u := Operators.spectralJets (Magnetic.symFormDomain p)
      (fun v => (Magnetic.magneticPair p v v).re) (Magnetic.magneticPair p) k
    let E := (Operators.minmax Operators.scalar (Magnetic.symFormDomain p)
      (fun v => (Magnetic.magneticPair p v v).re) k).toReal
    (∀ v ∈ Magnetic.formDomain p,
      Magnetic.magneticPair p v u = (E : ℂ) * inner ℂ (Operators.scalar v) (Operators.scalar u)) →
    (∀ᵐ X ∂Operators.torusLaw p.N p.M,
      Magnetic.transition p β.val (Operators.scalar u) X =
        ∫ Y in p.domain, Magnetic.symKernel p β X Y * Operators.scalar u Y
          ∂Operators.torusLaw p.N p.M) →
    Magnetic.boseTransition p β (Operators.scalar u) =
      (Real.exp (-β.val * E) : ℂ) • Operators.scalar u := by
  intro u E hweak hkernel
  have hs := selectedEigenfamily heigen p hp hne hpi
  exact bose_eigenvector_action hfk p hp β hspec hR u
    (symFormDomain_subset_formDomain p (hs.2.1 k)) (hs.2.2.1.norm_eq_one k) E
    (shiftedPair_left_eigen p (Magnetic.formDomain p) u E hweak) hkernel

end SFLean.Full.W.MGX118
