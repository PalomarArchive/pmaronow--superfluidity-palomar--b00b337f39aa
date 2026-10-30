module

public import SFLean.W.MGX119.SymmetricTests
public import Mathlib.Topology.Separation.GDelta

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX119
open SFLean.Full.Magnetic SFLean.Full.Operators

def torusToLp (p : Problem) : C(State p, ℂ) →L[ℂ] Hilbert p := by
  letI := torusLaw_finite p
  exact ContinuousMap.toLp 2 (torusLaw p.N p.M) ℂ

theorem smooth_named_dense (p : Problem) :
    DenseRange (fun f : OAI.HardSphere.smoothAlgebra p.N p.M =>
      torusToLp p (f : C(State p, ℂ))) := by
  letI := torusLaw_finite p
  letI : (torusLaw p.N p.M).WeaklyRegular := by rw [torusLaw_eq]; infer_instance
  exact (ContinuousMap.toLp_denseRange ℂ (torusLaw p.N p.M) ℂ (by simp)).comp
    (OAI.HardSphere.smoothAlgebra_dense p.N p.M).denseRange_val
      (ContinuousMap.toLp 2 (torusLaw p.N p.M) ℂ).continuous

theorem inner_pullback_invariant (p : Problem) {y : Hilbert p}
    (hy : ∀ σ : Equiv.Perm (Fin p.N),
      (fun X => y (torusPermute σ X)) =ᵐ[torusLaw p.N p.M] y)
    (σ : Equiv.Perm (Fin p.N)) (f : Hilbert p) :
    inner ℂ y (pullback p σ f) = inner ℂ y f := by
  have he : pullback p σ y = y := Lp.ext ((pullback_ae p σ y).trans (hy σ))
  have hi := (Lp.compMeasurePreservingₗᵢ ℂ _
    (permute_preserving p σ)).inner_map_map y f
  change inner ℂ (pullback p σ y) (pullback p σ f) = inner ℂ y f at hi
  rwa [he] at hi

theorem inner_smooth_test_zero (p : Problem) (hpi : PermutationInvariant p) {y : Hilbert p}
    (hy : ∀ σ : Equiv.Perm (Fin p.N),
      (fun X => y (torusPermute σ X)) =ᵐ[torusLaw p.N p.M] y)
    (ho : y ∈ (physicalSpace (symFormDomain p))ᗮ) {f : State p → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y)))
    (hsupp : tsupport f ⊆ p.domain) (hf : MemLp f 2 (torusLaw p.N p.M)) :
    inner ℂ y (hf.toLp f) = 0 := by
  have he := (Submodule.mem_orthogonal' (physicalSpace (symFormDomain p)) y).mp ho _
    (symmetrizedScalar_mem_physicalSpace p hpi hs hsupp hf)
  rw [inner_sum] at he
  simp only [inner_pullback_invariant p hy, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at he
  have hc : (Fintype.card (Equiv.Perm (Fin p.N)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp he).resolve_left hc

theorem cutoff_orthogonal_zero (p : Problem) (hpi : PermutationInvariant p) {y : Hilbert p}
    (hy : ∀ σ : Equiv.Perm (Fin p.N),
      (fun X => y (torusPermute σ X)) =ᵐ[torusLaw p.N p.M] y)
    (ho : y ∈ (physicalSpace (symFormDomain p))ᗮ) (η : OAI.HardSphere.SmoothMultiplier p.N p.M)
    (hηsupp : tsupport η.toFun ⊆ p.domain) (hη : MemLp η.toFun ∞ (torusLaw p.N p.M)) :
    OAI.L2Multiplier.clm (fun X => star (η.toFun X)) hη.star y = 0 := by
  letI := torusLaw_finite p
  apply (smooth_named_dense p).eq_zero_of_inner_left ℂ
  intro g
  change inner ℂ (OAI.L2Multiplier.clm (fun X => star (η.toFun X)) hη.star y)
    (ContinuousMap.toLp 2 (torusLaw p.N p.M) ℂ (g : C(State p, ℂ))) = 0
  refine (OAI.L2Multiplier.inner_clm_right η.toFun hη y
    (ContinuousMap.toLp 2 (torusLaw p.N p.M) ℂ (g : C(State p, ℂ)))).symm.trans ?_
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => (η.toFun * (g.val : State p → ℂ)) (project p.N p.M Y)) :=
    η.smooth.mul g.property
  have hprod : MemLp (η.toFun * (g.val : State p → ℂ)) 2 (torusLaw p.N p.M) :=
    (OAI.HardSphere.continuous_of_continuous_lift hs.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : OAI.L2Multiplier.clm η.toFun hη
      (ContinuousMap.toLp 2 (torusLaw p.N p.M) ℂ (g : C(State p, ℂ))) =
      hprod.toLp (η.toFun * (g.val : State p → ℂ)) := by
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm η.toFun hη
      (ContinuousMap.toLp 2 (torusLaw p.N p.M) ℂ (g : C(State p, ℂ))),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (torusLaw p.N p.M)
        (g : C(State p, ℂ)), hprod.coeFn_toLp] with X h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [he]
  exact inner_smooth_test_zero p hpi hy ho hs (tsupport_mul_subset_left.trans hηsupp) hprod

theorem orthogonal_zero_on_closed (p : Problem) (hU : IsOpen p.domain)
    (hpi : PermutationInvariant p) {y : Hilbert p}
    (hy : ∀ σ : Equiv.Perm (Fin p.N),
      (fun X => y (torusPermute σ X)) =ᵐ[torusLaw p.N p.M] y)
    (ho : y ∈ (physicalSpace (symFormDomain p))ᗮ)
    {K : Set (State p)} (hK : IsClosed K) (hKU : K ⊆ p.domain) :
    ∀ᵐ X ∂torusLaw p.N p.M, X ∈ K → y X = 0 := by
  letI := torusLaw_finite p
  obtain ⟨η, hη1, hηsupp⟩ := OAI.HardSphere.exists_smooth_cutoff p.N p.M hK hU hKU
  have hη : MemLp η.toFun ∞ (torusLaw p.N p.M) :=
    (OAI.HardSphere.continuous_of_continuous_lift η.smooth.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz := cutoff_orthogonal_zero p hpi hy ho η hηsupp hη
  filter_upwards [OAI.L2Multiplier.coe_clm (fun X => star (η.toFun X)) hη.star y,
    Lp.coeFn_zero ℂ 2 (torusLaw p.N p.M)] with X hX h0
  rw [hz, h0] at hX
  intro hXK
  simpa only [hη1 hXK, Pi.one_apply, star_one, one_mul, Pi.zero_apply] using hX.symm

theorem orthogonal_supportedSymmetric_zero (p : Problem) (hU : IsOpen p.domain)
    (hpi : PermutationInvariant p) {y : Hilbert p}
    (hy : y ∈ supportedSymmetric p hU)
    (ho : y ∈ (physicalSpace (symFormDomain p))ᗮ) : y = 0 := by
  obtain ⟨V, hV, hcover⟩ := isGδ_iff_eq_iInter_nat.mp hU.isClosed_compl.isGδ
  have hsub : ∀ n, (V n)ᶜ ⊆ p.domain := by
    intro n X hX
    by_contra hnot
    have hx : X ∈ p.domainᶜ := hnot
    rw [hcover] at hx
    exact hX (Set.mem_iInter.mp hx n)
  have hyp := (mem_supportedSymmetric p hU y).mp hy
  have hzero : ∀ n, ∀ᵐ X ∂torusLaw p.N p.M, X ∈ (V n)ᶜ → y X = 0 :=
    fun n => orthogonal_zero_on_closed p hU hpi hyp.2 ho (hV n).isClosed_compl (hsub n)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hzero, hyp.1,
    Lp.coeFn_zero ℂ 2 (torusLaw p.N p.M)] with X hX hout h0
  rw [h0]
  by_cases hx : X ∈ p.domain
  · have hn : X ∉ ⋂ n, V n := by simpa only [← hcover, mem_compl_iff, not_not] using hx
    simp only [mem_iInter, not_forall] at hn
    obtain ⟨n, hn⟩ := hn
    exact hX n hn
  · exact hout hx

theorem physicalSpace_eq_supportedSymmetric (p : Problem) (hU : IsOpen p.domain)
    (hpi : PermutationInvariant p) :
    physicalSpace (symFormDomain p) = supportedSymmetric p hU := by
  apply le_antisymm (physicalSpace_le_supportedSymmetric p hU)
  intro f hf
  let K := physicalSpace (symFormDomain p)
  letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨v, hv, w, hw, he⟩ := K.exists_add_mem_mem_orthogonal f
  have hvp := physicalSpace_le_supportedSymmetric p hU hv
  have hwp : w ∈ supportedSymmetric p hU := by
    have hp := (supportedSymmetric p hU).sub_mem hf hvp
    have hwf : w = f - v := by rw [he]; simp
    rwa [hwf]
  have hw0 := orthogonal_supportedSymmetric_zero p hU hpi hwp hw
  rw [hw0, add_zero] at he
  exact he.symm ▸ hv

end SFLean.Full.W.MGX119
