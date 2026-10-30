module

public import SFLean.W.OPW009.Tests
public import Mathlib.Topology.Separation.GDelta

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW009
open SFLean.Full.Operators

def torusToLp (N : ℕ) (L : Length) :
    C(Configuration N L, ℂ) →L[ℂ] TorusL2 N L := by
  letI := torusLaw_finite N L
  exact ContinuousMap.toLp 2 (torusLaw N L) ℂ

theorem smooth_named_dense (N : ℕ) (L : Length) :
    DenseRange (fun f : OAI.HardSphere.smoothAlgebra N L =>
      torusToLp N L (f : C(Configuration N L, ℂ))) := by
  letI := torusLaw_finite N L
  letI : (torusLaw N L).WeaklyRegular := by rw [torusLaw_eq]; infer_instance
  exact (ContinuousMap.toLp_denseRange ℂ (torusLaw N L) ℂ (by simp)).comp
    (OAI.HardSphere.smoothAlgebra_dense N L).denseRange_val
      (ContinuousMap.toLp 2 (torusLaw N L) ℂ).continuous

theorem inner_pullback_invariant {N : ℕ} {L : Length} {a : ℝ}
    {y : TorusL2 N L} (hy : y ∈ torusPhysical N L a)
    (σ : Equiv.Perm (Fin N)) (f : TorusL2 N L) :
    inner ℂ y (torusPullback σ f) = inner ℂ y f := by
  have he : torusPullback σ y = y :=
    Lp.ext ((torusPullback_ae σ y).trans (hy.2 σ))
  have hi := (Lp.compMeasurePreservingₗᵢ ℂ _
    (torusPermute_measurePreserving σ)).inner_map_map y f
  change inner ℂ (torusPullback σ y) (torusPullback σ f) = inner ℂ y f at hi
  rwa [he] at hi

theorem inner_smooth_test_zero {N : ℕ} {L : Length} {a : ℝ}
    {y : TorusL2 N L} (hy : y ∈ torusPhysical N L a)
    (ho : y ∈ (torusSpace N L a)ᗮ) {f : Configuration N L → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lift N => f (project N L Y)))
    (hsupp : tsupport f ⊆ torusAllowed N L a) (hf : MemLp f 2 (torusLaw N L)) :
    inner ℂ y (hf.toLp f) = 0 := by
  have he := (Submodule.mem_orthogonal' (torusSpace N L a) y).mp ho _
    (symmetrizedScalar_mem_space hs hsupp hf)
  rw [inner_sum] at he
  simp only [inner_pullback_invariant hy, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at he
  have hc : (Fintype.card (Equiv.Perm (Fin N)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp he).resolve_left hc

theorem cutoff_orthogonal_zero {N : ℕ} {L : Length} {a : ℝ}
    {y : TorusL2 N L} (hy : y ∈ torusPhysical N L a)
    (ho : y ∈ (torusSpace N L a)ᗮ) (η : OAI.HardSphere.SmoothMultiplier N L)
    (hηsupp : tsupport η.toFun ⊆ torusAllowed N L a)
    (hη : MemLp η.toFun ∞ (torusLaw N L)) :
    OAI.L2Multiplier.clm (fun X => star (η.toFun X)) hη.star y = 0 := by
  letI := torusLaw_finite N L
  apply (smooth_named_dense N L).eq_zero_of_inner_left ℂ
  intro g
  change inner ℂ (OAI.L2Multiplier.clm (fun X => star (η.toFun X)) hη.star y)
    (ContinuousMap.toLp 2 (torusLaw N L) ℂ (g : C(Configuration N L, ℂ))) = 0
  refine (OAI.L2Multiplier.inner_clm_right η.toFun hη y
    (ContinuousMap.toLp 2 (torusLaw N L) ℂ (g : C(Configuration N L, ℂ)))).symm.trans ?_
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => (η.toFun * (g.val : Configuration N L → ℂ)) (project N L Y)) :=
    η.smooth.mul g.property
  have hprod : MemLp (η.toFun * (g.val : Configuration N L → ℂ)) 2 (torusLaw N L) :=
    (OAI.HardSphere.continuous_of_continuous_lift hs.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : OAI.L2Multiplier.clm η.toFun hη
      (ContinuousMap.toLp 2 (torusLaw N L) ℂ (g : C(Configuration N L, ℂ))) =
      hprod.toLp (η.toFun * (g.val : Configuration N L → ℂ)) := by
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm η.toFun hη
      (ContinuousMap.toLp 2 (torusLaw N L) ℂ (g : C(Configuration N L, ℂ))),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (torusLaw N L)
        (g : C(Configuration N L, ℂ)), hprod.coeFn_toLp] with X h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [he]
  exact inner_smooth_test_zero hy ho hs (tsupport_mul_subset_left.trans hηsupp) hprod

theorem orthogonal_zero_on_closed {N : ℕ} {L : Length} {a : ℝ}
    (hU : IsOpen (torusAllowed N L a)) {y : TorusL2 N L}
    (hy : y ∈ torusPhysical N L a) (ho : y ∈ (torusSpace N L a)ᗮ)
    {K : Set (Configuration N L)} (hK : IsClosed K) (hKU : K ⊆ torusAllowed N L a) :
    ∀ᵐ X ∂torusLaw N L, X ∈ K → y X = 0 := by
  letI := torusLaw_finite N L
  obtain ⟨η, hη1, hηsupp⟩ := OAI.HardSphere.exists_smooth_cutoff N L hK hU hKU
  have hη : MemLp η.toFun ∞ (torusLaw N L) :=
    (OAI.HardSphere.continuous_of_continuous_lift η.smooth.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz := cutoff_orthogonal_zero hy ho η hηsupp hη
  filter_upwards [OAI.L2Multiplier.coe_clm (fun X => star (η.toFun X)) hη.star y,
    Lp.coeFn_zero ℂ 2 (torusLaw N L)] with X hX h0
  rw [hz, h0] at hX
  intro hXK
  simpa only [hη1 hXK, Pi.one_apply, star_one, one_mul, Pi.zero_apply] using hX.symm

theorem orthogonal_physical_zero {N : ℕ} {L : Length} {a : ℝ}
    (hU : IsOpen (torusAllowed N L a)) {y : TorusL2 N L}
    (hy : y ∈ torusPhysical N L a) (ho : y ∈ (torusSpace N L a)ᗮ) : y = 0 := by
  obtain ⟨V, hV, hcover⟩ := isGδ_iff_eq_iInter_nat.mp hU.isClosed_compl.isGδ
  have hsub : ∀ n, (V n)ᶜ ⊆ torusAllowed N L a := by
    intro n X hX
    by_contra hnot
    have hx : X ∈ (torusAllowed N L a)ᶜ := hnot
    rw [hcover] at hx
    exact hX (Set.mem_iInter.mp hx n)
  have hzero : ∀ n, ∀ᵐ X ∂torusLaw N L, X ∈ (V n)ᶜ → y X = 0 :=
    fun n => orthogonal_zero_on_closed hU hy ho (hV n).isClosed_compl (hsub n)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hzero, hy.1,
    Lp.coeFn_zero ℂ 2 (torusLaw N L)] with X hX hout h0
  rw [h0]
  by_cases hx : X ∈ torusAllowed N L a
  · have hn : X ∉ ⋂ n, V n := by simpa only [← hcover, mem_compl_iff, not_not] using hx
    simp only [mem_iInter, not_forall] at hn
    obtain ⟨n, hn⟩ := hn
    exact hX n hn
  · exact hout hx

theorem TorusCarrierDensityStatement_holds : TorusCarrierDensityStatement := by
  intro N L a hU
  apply Set.Subset.antisymm (torusSpace_subset_physical hU)
  intro f hf
  let K := torusSpace N L a
  have hK : IsClosed (K : Set (TorusL2 N L)) := Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace K := hK.completeSpace_coe
  obtain ⟨v, hv, w, hw, he⟩ := K.exists_add_mem_mem_orthogonal f
  have hvp := torusSpace_subset_physical hU hv
  have hwp : w ∈ torusPhysical N L a := by
    have hp := (torusPhysicalModule N L a hU).sub_mem
      ((mem_torusPhysicalModule hU f).mpr hf) ((mem_torusPhysicalModule hU v).mpr hvp)
    have hwf : w = f - v := by rw [he]; simp
    rw [hwf]
    exact (mem_torusPhysicalModule hU _).mp hp
  have hw0 := orthogonal_physical_zero hU hwp hw
  rw [hw0, add_zero] at he
  exact he.symm ▸ hv

end SFLean.Full.W.OPW009
