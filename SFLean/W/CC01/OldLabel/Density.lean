module

public import SFLean.W.CC01.OldLabel.DensityTests

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.OldLabel
open SFLean.Full.Operators SFLean.Full.Normal

def oldPhysicalModule (n : ℕ) (L : Length) (a : ℝ) :
    Submodule ℂ (TorusL2 (n + 1) L) :=
  (OPW009.outsideMultiplier (n + 1) L a (torusGeometry (n + 1) L a).1).ker ⊓
    ⨅ σ : Equiv.Perm (Fin n), (NIX021.oldPullback (L := L) σ -
      ContinuousLinearMap.id ℂ (TorusL2 (n + 1) L)).ker

theorem mem_oldPhysicalModule (n : ℕ) (L : Length) (a : ℝ)
    (f : TorusL2 (n + 1) L) : f ∈ oldPhysicalModule n L a ↔
      (∀ᵐ X ∂torusLaw (n + 1) L, X ∉ torusAllowed (n + 1) L a → f X = 0) ∧
        ∀ σ : Equiv.Perm (Fin n), NIX021.oldPullback σ f = f := by
  simp only [oldPhysicalModule, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  change (_ = 0 ∧ ∀ σ, NIX021.oldPullback σ f - f = 0) ↔ _
  simp only [sub_eq_zero]
  exact and_congr
    (OPW009.outsideMultiplier_eq_zero_iff (torusGeometry (n + 1) L a).1 f) Iff.rfl

theorem oldPhysicalModule_isClosed (n : ℕ) (L : Length) (a : ℝ) :
    IsClosed (oldPhysicalModule n L a : Set (TorusL2 (n + 1) L)) := by
  simp only [oldPhysicalModule, Submodule.coe_inf, Submodule.coe_iInf]
  exact (OPW009.outsideMultiplier (n + 1) L a
    (torusGeometry (n + 1) L a).1).isClosed_ker.inter
      (isClosed_iInter fun σ => (NIX021.oldPullback (L := L) σ -
        ContinuousLinearMap.id ℂ (TorusL2 (n + 1) L)).isClosed_ker)

theorem distinguishedSpace_subset_oldPhysical (n : ℕ) (L : Length) (a : ℝ) :
    physicalSpace (distinguishedDomain n L a) ≤ oldPhysicalModule n L a := by
  have hs : ∀ u ∈ distinguishedSmoothJets n L a, scalar u ∈ oldPhysicalModule n L a := by
    rintro u hu
    apply (mem_oldPhysicalModule n L a (scalar u)).mpr
    refine ⟨?_, fun σ => NIX021.distinguishedSmoothJets_oldPullback hu σ⟩
    rcases hu with ⟨f, _, _, hf, _, h0, hg, rfl⟩
    filter_upwards [h0.coeFn_toLp] with X hX
    intro hout
    change h0.toLp f X = 0
    rw [hX]
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hout (hf hmem))
  have hd : distinguishedDomain n L a ⊆
      (scalar : TorusJet (n + 1) L → TorusL2 (n + 1) L) ⁻¹'
        (oldPhysicalModule n L a : Set _) :=
    closure_minimal hs ((oldPhysicalModule_isClosed n L a).preimage OPW009.scalar_continuous)
  apply Submodule.topologicalClosure_minimal _ _ (oldPhysicalModule_isClosed n L a)
  apply Submodule.span_le.mpr
  rintro f ⟨u, hu, rfl⟩
  exact hd hu

theorem inner_oldPullback_invariant {n : ℕ} {L : Length} {a : ℝ}
    {y : TorusL2 (n + 1) L} (hy : y ∈ oldPhysicalModule n L a)
    (σ : Equiv.Perm (Fin n)) (f : TorusL2 (n + 1) L) :
    inner ℂ y (NIX021.oldPullback σ f) = inner ℂ y f := by
  have he := (mem_oldPhysicalModule n L a y).mp hy
  have hi := NIX021.oldPullback_inner σ y f
  rwa [he.2 σ] at hi

theorem inner_oldSmooth_test_zero {n : ℕ} {L : Length} {a : ℝ}
    {y : TorusL2 (n + 1) L} (hy : y ∈ oldPhysicalModule n L a)
    (ho : y ∈ (physicalSpace (distinguishedDomain n L a))ᗮ)
    {f : Configuration (n + 1) L → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift (n + 1) => f (project (n + 1) L Y)))
    (hsupp : tsupport f ⊆ torusAllowed (n + 1) L a)
    (hf : MemLp f 2 (torusLaw (n + 1) L)) : inner ℂ y (hf.toLp f) = 0 := by
  have he := (Submodule.mem_orthogonal' (physicalSpace (distinguishedDomain n L a)) y).mp ho _
    (oldSymmetrizedScalar_mem_space hs hsupp hf)
  rw [inner_sum] at he
  simp only [inner_oldPullback_invariant hy, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at he
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp he).resolve_left hc

theorem oldCutoff_orthogonal_zero {n : ℕ} {L : Length} {a : ℝ}
    {y : TorusL2 (n + 1) L} (hy : y ∈ oldPhysicalModule n L a)
    (ho : y ∈ (physicalSpace (distinguishedDomain n L a))ᗮ)
    (η : OAI.HardSphere.SmoothMultiplier (n + 1) L)
    (hηsupp : tsupport η.toFun ⊆ torusAllowed (n + 1) L a)
    (hη : MemLp η.toFun ∞ (torusLaw (n + 1) L)) :
    OAI.L2Multiplier.clm (fun X => star (η.toFun X)) hη.star y = 0 := by
  letI := OPW009.torusLaw_finite (n + 1) L
  apply (OPW009.smooth_named_dense (n + 1) L).eq_zero_of_inner_left ℂ
  intro g
  change inner ℂ (OAI.L2Multiplier.clm (fun X => star (η.toFun X)) hη.star y)
    (ContinuousMap.toLp 2 (torusLaw (n + 1) L) ℂ
      (g : C(Configuration (n + 1) L, ℂ))) = 0
  refine (OAI.L2Multiplier.inner_clm_right η.toFun hη y
    (ContinuousMap.toLp 2 (torusLaw (n + 1) L) ℂ
      (g : C(Configuration (n + 1) L, ℂ)))).symm.trans ?_
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift (n + 1) =>
        (η.toFun * (g.val : Configuration (n + 1) L → ℂ)) (project (n + 1) L Y)) :=
    η.smooth.mul g.property
  have hp : MemLp (η.toFun * (g.val : Configuration (n + 1) L → ℂ))
      2 (torusLaw (n + 1) L) :=
    (OAI.HardSphere.continuous_of_continuous_lift hs.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : OAI.L2Multiplier.clm η.toFun hη
      (ContinuousMap.toLp 2 (torusLaw (n + 1) L) ℂ
        (g : C(Configuration (n + 1) L, ℂ))) =
      hp.toLp (η.toFun * (g.val : Configuration (n + 1) L → ℂ)) := by
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm η.toFun hη
      (ContinuousMap.toLp 2 (torusLaw (n + 1) L) ℂ
        (g : C(Configuration (n + 1) L, ℂ))),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (torusLaw (n + 1) L)
        (g : C(Configuration (n + 1) L, ℂ)), hp.coeFn_toLp] with X h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [he]
  exact inner_oldSmooth_test_zero hy ho hs (tsupport_mul_subset_left.trans hηsupp) hp

theorem oldOrthogonal_zero_on_closed {n : ℕ} {L : Length} {a : ℝ}
    {y : TorusL2 (n + 1) L} (hy : y ∈ oldPhysicalModule n L a)
    (ho : y ∈ (physicalSpace (distinguishedDomain n L a))ᗮ)
    {K : Set (Configuration (n + 1) L)} (hK : IsClosed K)
    (hKU : K ⊆ torusAllowed (n + 1) L a) :
    ∀ᵐ X ∂torusLaw (n + 1) L, X ∈ K → y X = 0 := by
  letI := OPW009.torusLaw_finite (n + 1) L
  obtain ⟨η, hη1, hηsupp⟩ := OAI.HardSphere.exists_smooth_cutoff (n + 1) L hK
    (torusGeometry (n + 1) L a).1 hKU
  have hη : MemLp η.toFun ∞ (torusLaw (n + 1) L) :=
    (OAI.HardSphere.continuous_of_continuous_lift η.smooth.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz := oldCutoff_orthogonal_zero hy ho η hηsupp hη
  filter_upwards [OAI.L2Multiplier.coe_clm (fun X => star (η.toFun X)) hη.star y,
    Lp.coeFn_zero ℂ 2 (torusLaw (n + 1) L)] with X hX h0
  rw [hz, h0] at hX
  intro hXK
  simpa only [hη1 hXK, Pi.one_apply, star_one, one_mul, Pi.zero_apply] using hX.symm

theorem oldOrthogonal_physical_zero {n : ℕ} {L : Length} {a : ℝ}
    {y : TorusL2 (n + 1) L} (hy : y ∈ oldPhysicalModule n L a)
    (ho : y ∈ (physicalSpace (distinguishedDomain n L a))ᗮ) : y = 0 := by
  obtain ⟨V, hV, hcover⟩ := isGδ_iff_eq_iInter_nat.mp
    (torusGeometry (n + 1) L a).1.isClosed_compl.isGδ
  have hsub : ∀ j, (V j)ᶜ ⊆ torusAllowed (n + 1) L a := by
    intro j X hX
    by_contra hnot
    have hx : X ∈ (torusAllowed (n + 1) L a)ᶜ := hnot
    rw [hcover] at hx
    exact hX (Set.mem_iInter.mp hx j)
  have hz : ∀ j, ∀ᵐ X ∂torusLaw (n + 1) L, X ∈ (V j)ᶜ → y X = 0 :=
    fun j => oldOrthogonal_zero_on_closed hy ho (hV j).isClosed_compl (hsub j)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hz, ((mem_oldPhysicalModule n L a y).mp hy).1,
    Lp.coeFn_zero ℂ 2 (torusLaw (n + 1) L)] with X hX hout h0
  rw [h0]
  by_cases hx : X ∈ torusAllowed (n + 1) L a
  · have hn : X ∉ ⋂ j, V j := by
      simpa only [← hcover, mem_compl_iff, not_not] using hx
    simp only [mem_iInter, not_forall] at hn
    obtain ⟨j, hj⟩ := hn
    exact hX j hj
  · exact hout hx

theorem oldPhysicalModule_eq_space (n : ℕ) (L : Length) (a : ℝ) :
    oldPhysicalModule n L a = physicalSpace (distinguishedDomain n L a) := by
  apply le_antisymm ?_ (distinguishedSpace_subset_oldPhysical n L a)
  intro f hf
  let K := physicalSpace (distinguishedDomain n L a)
  have hK : IsClosed (K : Set (TorusL2 (n + 1) L)) := Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace K := hK.completeSpace_coe
  obtain ⟨v, hv, w, hw, he⟩ := K.exists_add_mem_mem_orthogonal f
  have hvp := distinguishedSpace_subset_oldPhysical n L a hv
  have hwp : w ∈ oldPhysicalModule n L a := by
    have hp := (oldPhysicalModule n L a).sub_mem hf hvp
    have hwf : w = f - v := by rw [he]; simp
    rwa [hwf]
  have hw0 := oldOrthogonal_physical_zero hwp hw
  rw [hw0, add_zero] at he
  exact he.symm ▸ hv

theorem oldKernelRow_mem_space (n : ℕ) (L : Length) (a : ℝ)
    (β : SFLean.Full.Defs.Paths.Duration) (X : Configuration (n + 1) L) :
    oldKernelRow n L a β X ∈ physicalSpace (distinguishedDomain n L a) := by
  rw [← oldPhysicalModule_eq_space]
  exact (mem_oldPhysicalModule n L a _).mpr
    ⟨oldKernelRow_supported n L a β X, oldKernelRow_invariant n L a β X⟩

end SFLean.Full.W.CC01.OldLabel
