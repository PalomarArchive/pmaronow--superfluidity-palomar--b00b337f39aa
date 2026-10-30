module

public import SFLean.W.CC01.CFK.JetMultiplier
public import SFLean.W.OPW010.Symmetrization
public import SFLean.W.F2OP008.Geometry
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CC01.CFK

theorem compact_symmetric_cutoff {N : ℕ} {U : Set R3} {a : ℝ} (hU : IsOpen U)
    {K : Set (Ambient N)} (hK : IsCompact K) (hKΩ : K ⊆ containerAllowed N U a)
    (hKi : ∀ (σ : Equiv.Perm (Fin N)) X, X ∈ K → ambientPermute σ X ∈ K) :
    ∃ f : Ambient N → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ containerAllowed N U a ∧
      (∀ (σ : Equiv.Perm (Fin N)) X, f (ambientPermute σ X) = f X) ∧
      (∀ X, 0 ≤ f X ∧ f X ≤ 1) ∧ ∀ X ∈ K, f X = 1 := by
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK
    (F2OP008.containerAllowed_isOpen N U a hU) hKΩ
  obtain ⟨g, hg, hgr, hgs, hg1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo hK.isClosed hKV
  have hgc : HasCompactSupport g := by
    rw [HasCompactSupport, tsupport, hgs]
    exact hVc
  have hgt : tsupport g ⊆ containerAllowed N U a := by
    rw [tsupport, hgs]
    exact hVΩ
  let m : ℝ := Fintype.card (Equiv.Perm (Fin N))
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  let f := fun X => m⁻¹ * OPW010.symmetrize g X
  refine ⟨f, contDiff_const.mul (OPW010.symmetrize_smooth hg),
    (OPW010.symmetrize_compact hgc).mul_left, ?_, ?_, ?_, ?_⟩
  · exact (tsupport_mul_subset_right.trans (OPW010.symmetrize_support hgt hU))
  · intro σ X
    dsimp [f]
    rw [OPW010.symmetrize_invariant]
  · intro X
    have hn : 0 ≤ OPW010.symmetrize g X :=
      Finset.sum_nonneg (fun σ _ => (hgr ⟨_, rfl⟩).1)
    have hl : OPW010.symmetrize g X ≤ m := by
      calc
        _ ≤ ∑ _σ : Equiv.Perm (Fin N), (1 : ℝ) :=
          Finset.sum_le_sum (fun σ _ => (hgr ⟨_, rfl⟩).2)
        _ = m := by simp [m]
    exact ⟨mul_nonneg (inv_nonneg.mpr hm.le) hn,
      (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hm.le)).trans_eq (inv_mul_cancel₀ hm.ne')⟩
  · intro X hX
    have he : OPW010.symmetrize g X = m := by
      dsimp only [OPW010.symmetrize]
      simp only [(fun σ => (hg1 _).mp (hKi σ X hX)), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      rfl
    dsimp only [f]
    rw [he, inv_mul_cancel₀ hm.ne']

theorem compact_derivative_memLp_top {N : ℕ} (f : Ambient N → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (p : Direction N) :
    MemLp (ambientDerivative N f p) ∞ (ambientLaw N) := by
  exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
    (hc.fderiv_apply ℝ (EuclideanSpace.basisFun (Direction N) ℝ p)) (ambientLaw N)

set_option maxHeartbeats 600000 in
def cutoffMultiplier {N : ℕ} (f : Ambient N → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f)
    (hi : ∀ (σ : Equiv.Perm (Fin N)) X, f (ambientPermute σ X) = f X) :
    JetMultiplier N := by
  let F : Ambient N → ℂ := fun X => (f X : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  have hFc : HasCompactSupport F := hc.comp_left (g := Complex.ofReal) rfl
  have hFb : MemLp F ∞ (ambientLaw N) :=
    hF.continuous.memLp_top_of_hasCompactSupport hFc (ambientLaw N)
  have hFd : ∀ p : Direction N, MemLp (ambientDerivative N F p) ∞ (ambientLaw N) :=
    compact_derivative_memLp_top F hF hFc
  exact ⟨F, hF, fun σ X => congrArg Complex.ofReal (hi σ X), hFb, hFd⟩

/-- Compact support inside the allowed set transfers an existing Euclidean jet lift. -/
theorem containerDomain_of_compact_support {N : ℕ} {U V : Set R3} {a b : ℝ}
    (hU : IsOpen U) {K : Set (Ambient N)} (hK : IsCompact K)
    (hKΩ : K ⊆ containerAllowed N U a)
    (hKi : ∀ (σ : Equiv.Perm (Fin N)) X, X ∈ K → ambientPermute σ X ∈ K)
    {u : ContainerJet N} (hu : u ∈ containerFormDomain N V b)
    (hz : ∀ᵐ X ∂ambientLaw N, X ∉ K → scalar u X = 0) :
    u ∈ containerFormDomain N U a := by
  obtain ⟨f, hf, hc, hs, hi, _, h1⟩ := compact_symmetric_cutoff hU hK hKΩ hKi
  let χ := cutoffMultiplier f hf hc hi
  have he : scalar (χ.onJet u) = scalar u := by
    rw [multiplier_scalar]
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm χ.toFun χ.bounded (scalar u), hz] with X hX hz
    rw [JetMultiplier.onScalar, hX]
    change (f X : ℂ) * scalar u X = scalar u X
    by_cases hk : X ∈ K
    · rw [h1 X hk, Complex.ofReal_one, one_mul]
    · rw [hz hk, mul_zero]
  have heq := OPW008.ContainerScalarInjectiveStatement_holds N V b
    (multiplier_mem_domain χ hu) hu he
  rw [← heq]
  apply multiplier_mem_domain_of_support χ _ hu
  exact (tsupport_comp_subset (g := Complex.ofReal) (by simp) f).trans hs

/-- Closed supports in a bounded container need no symmetry assumption of their own. -/
theorem containerDomain_of_closed_support {N : ℕ} {U V : Set R3} {a b : ℝ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) {K : Set (Ambient N)}
    (hK : IsClosed K) (hKΩ : K ⊆ containerAllowed N U a)
    {u : ContainerJet N} (hu : u ∈ containerFormDomain N V b)
    (hz : ∀ᵐ X ∂ambientLaw N, X ∉ K → scalar u X = 0) :
    u ∈ containerFormDomain N U a := by
  have hKc : IsCompact K :=
    ((F2OP008.containerAllowed_isBounded N U a hb).subset hKΩ).isCompact_closure.of_isClosed_subset
      hK subset_closure
  let S := ⋃ σ : Equiv.Perm (Fin N), ambientPermute σ '' K
  have hSc : IsCompact S := isCompact_iUnion fun σ =>
    hKc.image (OPW010.permutation σ).continuous
  have hSΩ : S ⊆ containerAllowed N U a := by
    intro X hX
    obtain ⟨σ, Y, hY, rfl⟩ := mem_iUnion.mp hX
    exact ((containerGeometry N U a hU).2 σ Y).mp (hKΩ hY)
  have hKS : K ⊆ S := by
    intro X hX
    apply mem_iUnion.mpr
    refine ⟨1, X, hX, ?_⟩
    ext p
    simp [ambientPermute]
  have hSi (τ : Equiv.Perm (Fin N)) (X : Ambient N) (hX : X ∈ S) :
      ambientPermute τ X ∈ S := by
    obtain ⟨σ, Y, hY, rfl⟩ := mem_iUnion.mp hX
    exact mem_iUnion.mpr ⟨σ * τ, Y, hY, rfl⟩
  apply containerDomain_of_compact_support hU hSc hSΩ hSi hu
  filter_upwards [hz] with X hX
  exact fun hn => hX (fun hk => hn (hKS hk))

end SFLean.Full.W.CC01.CFK
