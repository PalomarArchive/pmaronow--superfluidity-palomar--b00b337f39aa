module

public import SFLean.W.F2OP007.SymmetricPairing
public import SFLean.W.OPW003.FormDomainEquality

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2OP007

open SFLean.Full.Operators

theorem donorJet_pair (N : ℕ) (L : Length) (u v : TorusJet N L) :
    OAI.HardSphere.Variational.gradientPairing
      (oaiJetMap (scalarTransport N L) u) (oaiJetMap (scalarTransport N L) v) =
      kineticPair u v := by
  apply Finset.sum_congr rfl
  intro p _
  exact (scalarTransport N L).inner_map_map _ _

theorem donorJet_domain (N : ℕ) (L : Length) (a : ℝ) :
    oaiJetMap (scalarTransport N L) '' torusFormDomain N L a =
      (OAI.HardSphere.groundFormSubmodule N L a : Set _) :=
  OPW003.OAIFormDomainEqualityStatement_holds OPW009.torusLaw_eq N L a
    (scalarTransport N L) (scalarTransport_ae N L)

theorem full_weak_eigen_equation (N : ℕ) (L : Length) (a E : ℝ)
    (u : TorusJet N L) (hu : u ∈ torusFormDomain N L a)
    (heigen : ∀ v ∈ torusFormDomain N L a,
      kineticPair v u = (E : ℂ) * inner ℂ (scalar v) (scalar u)) :
    ∀ v ∈ OAI.HardSphere.dirichletDomain N L a,
      OAI.HardSphere.Variational.gradientPairing (oaiJetMap (scalarTransport N L) u) v =
        (E : ℂ) * inner ℂ (oaiJetMap (scalarTransport N L) u).1 v.1 := by
  let U := oaiJetMap (scalarTransport N L) u
  have hU : U ∈ OAI.HardSphere.groundFormSubmodule N L a := by
    change U ∈ (OAI.HardSphere.groundFormSubmodule N L a : Set _)
    rw [← donorJet_domain N L a]
    exact ⟨u, hu, rfl⟩
  obtain ⟨hUd, hUb⟩ := OAI.HardSphere.mem_groundFormSubmodule.mp hU
  have hsym (v : OAI.HardSphere.Jet N L)
      (hv : v ∈ OAI.HardSphere.groundFormSubmodule N L a) :
      OAI.HardSphere.Variational.gradientPairing U v =
        (E : ℂ) * inner ℂ U.1 v.1 := by
    change v ∈ (OAI.HardSphere.groundFormSubmodule N L a : Set _) at hv
    rw [← donorJet_domain N L a] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have h := congrArg (starRingEnd ℂ) (heigen w hw)
    simpa only [U, ← donorJet_pair N L, oaiJetMap,
      (scalarTransport N L).inner_map_map, map_mul, Complex.conj_ofReal,
      inner_conj_symm, OAI.HardSphere.Variational.gradientPairing, map_sum] using h
  have hperm (σ : Equiv.Perm (Fin N)) : OAI.HardSphere.permutationJet σ U = U :=
    OAI.HardSphere.dirichlet_scalar_injective
      (OAI.HardSphere.permutationJet_mem_domain σ hUd) hUd
      ((OAI.HardSphere.bosonic_iff_pullback U.1).mp hUb σ)
  intro v hv
  let w : OAI.HardSphere.Jet N L :=
    ∑ σ : Equiv.Perm (Fin N), OAI.HardSphere.permutationJet σ v
  have hwd : w ∈ OAI.HardSphere.dirichletDomain N L a :=
    (OAI.HardSphere.dirichletSubmodule N L a).sum_mem
      (fun σ _ => OAI.HardSphere.permutationJet_mem_domain σ hv)
  have hwb : OAI.HardSphere.bosonic w.1 := by
    dsimp only [w]
    rw [Prod.fst_sum]
    exact OAI.HardSphere.bosonic_sum_permutationPullback v.1
  have hgp (σ : Equiv.Perm (Fin N)) :
      OAI.HardSphere.Variational.gradientPairing U (OAI.HardSphere.permutationJet σ v) =
        OAI.HardSphere.Variational.gradientPairing U v := by
    conv_lhs => rw [← hperm σ]
    exact OAI.HardSphere.gradientPairing_permutationJet σ U v
  have hip (σ : Equiv.Perm (Fin N)) :
      inner ℂ U.1 (OAI.HardSphere.permutationJet σ v).1 = inner ℂ U.1 v.1 := by
    calc
      _ = inner ℂ (OAI.HardSphere.permutationPullback σ U.1)
          (OAI.HardSphere.permutationPullback σ v.1) := by
        rw [(OAI.HardSphere.bosonic_iff_pullback U.1).mp hUb σ]
        rfl
      _ = _ := OAI.HardSphere.inner_permutationPullback σ U.1 v.1
  have he := hsym w (OAI.HardSphere.mem_groundFormSubmodule.mpr ⟨hwd, hwb⟩)
  simp only [w, OAI.HardSphere.gradientPairing_sum_right, hgp, Prod.fst_sum,
    inner_sum, hip, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  apply mul_left_cancel₀ (show (Fintype.card (Equiv.Perm (Fin N)) : ℂ) ≠ 0 by
    exact_mod_cast Fintype.card_ne_zero)
  rw [he]
  ring

theorem donor_formHeat_weak_eigen (N : ℕ) (L : Length) (a E : ℝ)
    (u : OAI.HardSphere.Jet N L) (hu : u ∈ OAI.HardSphere.dirichletDomain N L a)
    (hE : 0 ≤ E) (heigen : ∀ v ∈ OAI.HardSphere.dirichletDomain N L a,
      OAI.HardSphere.Variational.gradientPairing u v = (E : ℂ) * inner ℂ u.1 v.1)
    (t : ℝ) (ht : 0 < t) :
    OAI.HardSphere.formHeat N L a t u.1 = (Real.exp (-t * E) : ℂ) • u.1 := by
  let ug : OAI.HardSphere.hilbertDomain N L a :=
    ⟨(OAI.HardSphere.hilbertJetEquiv N L).symm u, by
      change OAI.HardSphere.hilbertJetEquiv N L
        ((OAI.HardSphere.hilbertJetEquiv N L).symm u) ∈
          OAI.HardSphere.dirichletSubmodule N L a
      simpa using hu⟩
  have hne : 1 + (E : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (show (0 : ℝ) < 1 + E by linarith))
  have hadj : (OAI.HardSphere.scalarEmbedding N L a).adjoint u.1 =
      ((1 + (E : ℂ))⁻¹) • ug := by
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left]
    have hg : inner ℂ ug v =
        (1 + (E : ℂ)) * inner ℂ u.1 (OAI.HardSphere.scalarEmbedding N L a v) := by
      change inner ℂ (ug : OAI.HardSphere.HilbertJet N L)
        (v : OAI.HardSphere.HilbertJet N L) = _
      rw [OAI.HardSphere.hilbertJet_inner]
      have hgu : OAI.HardSphere.hilbertJetEquiv N L (ug : OAI.HardSphere.HilbertJet N L) = u := by
        simp [ug]
      rw [hgu]
      change inner ℂ u.1 ((OAI.HardSphere.hilbertJetEquiv N L)
        (v : OAI.HardSphere.HilbertJet N L)).1 +
        OAI.HardSphere.Variational.gradientPairing u
          ((OAI.HardSphere.hilbertJetEquiv N L) (v : OAI.HardSphere.HilbertJet N L)) = _
      rw [heigen ((OAI.HardSphere.hilbertJetEquiv N L)
        (v : OAI.HardSphere.HilbertJet N L)) v.property]
      change inner ℂ u.1 (OAI.HardSphere.scalarEmbedding N L a v) +
        (E : ℂ) * inner ℂ u.1 (OAI.HardSphere.scalarEmbedding N L a v) = _
      ring
    rw [hg]
    simp only [map_inv₀, map_add, map_one, Complex.conj_ofReal]
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hr : OAI.HardSphere.formResolvent N L a u.1 = ((1 + E)⁻¹ : ℝ) • u.1 := by
    rw [← IsScalarTower.algebraMap_smul ℂ ((1 + E)⁻¹ : ℝ) u.1]
    change OAI.HardSphere.formResolvent N L a u.1 = (((1 + E)⁻¹ : ℝ) : ℂ) • u.1
    simp only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
    change OAI.HardSphere.scalarEmbedding N L a
      ((OAI.HardSphere.scalarEmbedding N L a).adjoint u.1) = _
    rw [hadj, map_smul]
    rfl
  rw [OAI.HardSphere.formHeat, OAI.HardSphere.cfc_eigen_apply _
    (OAI.HardSphere.formResolvent_isPositive N L a).isSelfAdjoint _
    (OAI.HardSphere.heatScalar_smooth t).continuous _
    ((OAI.HardSphere.heatScalar_smooth t).differentiable (by norm_num)).differentiableAt _ hr,
    OAI.HardSphere.heatScalar_resolvent ht hE]
  exact (IsScalarTower.algebraMap_smul ℂ _ _).symm

end SFLean.Full.W.F2OP007
