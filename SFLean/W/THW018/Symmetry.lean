module

public import SFLean.W.THW018.ScalarCore
public import OAI.Analysis.HardSphere.Geometry.FirstVariation

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW018
open SFLean.Full.Thermal.Energy

def symmetrizeScalar (g : Geometry) (j : ℕ) : Scalar g j →L[ℂ] Scalar g j :=
  (Fintype.card (Equiv.Perm (Fin j)) : ℂ)⁻¹ •
    ∑ π : Equiv.Perm (Fin j), (reindexScalar g j π).toContinuousLinearMap

theorem symmetrizeScalar_apply (g : Geometry) (j : ℕ) (f : Scalar g j) :
    symmetrizeScalar g j f = (Fintype.card (Equiv.Perm (Fin j)) : ℂ)⁻¹ •
      ∑ π : Equiv.Perm (Fin j), reindexScalar g j π f := by
  simp [symmetrizeScalar, ContinuousLinearMap.sum_apply]

theorem symmetrizeScalar_fixed (g : Geometry) (j : ℕ) (f : Scalar g j)
    (hf : ∀ π : Equiv.Perm (Fin j),
      (fun X => f (fun i => X (π i))) =ᵐ[configLaw g j] f) :
    symmetrizeScalar g j f = f := by
  rw [symmetrizeScalar_apply]
  have hfix := (symmetric_iff_reindexScalar g j f).mp hf
  simp only [hfix, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast Fintype.card_ne_zero

theorem allowed_reindex (g : Geometry) (r : ℝ) (j : ℕ) (π : Equiv.Perm (Fin j))
    (X : Config j) : (fun i => X (π i)) ∈ allowed g r j univ ↔ X ∈ allowed g r j univ := by
  constructor
  · rintro ⟨hregion, hdist⟩
    refine ⟨fun i => ?_, fun i k hik => ?_⟩
    · simpa using hregion (π.symm i)
    · simpa using hdist (π.symm i) (π.symm k) (π.symm.injective.ne hik)
  · rintro ⟨hregion, hdist⟩
    exact ⟨fun i => hregion (π i), fun i k hik => hdist (π i) (π k) (π.injective.ne hik)⟩

theorem derivative_reindex (j : ℕ) {f : Config j → ℂ}
    (hf : Differentiable ℝ f) (π : Equiv.Perm (Fin j)) (p : Direction j) :
    derivative j (f ∘ OAI.HardSphere.permuteLift π) p =
      derivative j f (π.symm p.1, p.2) ∘ OAI.HardSphere.permuteLift π := by
  funext X
  unfold derivative
  rw [fderiv_comp _ (hf _)
    (OAI.HardSphere.permuteLift π).differentiableAt,
    (OAI.HardSphere.permuteLift π).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    OAI.HardSphere.permuteLift_direction]
  rfl

theorem sum_reindex_mem_symmetric_core (g : Geometry) (r : ℝ) (j : ℕ)
    {u : Jet g j} (hu : u ∈ smoothCore g r j univ false) :
    (∑ π : Equiv.Perm (Fin j), reindexScalar g j π u.1) ∈
      scalarCoreSubmodule g r j true := by
  rcases hu with ⟨f, hf, hp, hc, hs, _, hLp, hd, rfl⟩
  let H (π : Equiv.Perm (Fin j)) := f ∘ OAI.HardSphere.permuteLift π
  let F := ∑ π : Equiv.Perm (Fin j), H π
  have hHs (π : Equiv.Perm (Fin j)) : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (H π) :=
    hf.comp (OAI.HardSphere.permuteLift π).contDiff
  have hHLp (π : Equiv.Perm (Fin j)) : MemLp (H π) 2 (configLaw g j) :=
    hLp.comp_measurePreserving (reindex_measurePreserving g j π)
  have hHD (π : Equiv.Perm (Fin j)) (p : Direction j) :
      MemLp (derivative j (H π) p) 2 (configLaw g j) := by
    rw [derivative_reindex j (hf.differentiable (by simp)) π p]
    exact (hd (π.symm p.1, p.2)).comp_measurePreserving (reindex_measurePreserving g j π)
  have hHt (π : Equiv.Perm (Fin j)) : tsupport (H π) ⊆ allowed g r j univ := by
    intro X hX
    apply (allowed_reindex g r j π X).mp
    exact hs (tsupport_comp_subset_preimage f (OAI.HardSphere.permuteLift π).continuous hX)
  have hFs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F :=
    by
      simpa only [F, ← Finset.sum_apply] using
        (ContDiff.sum (s := Finset.univ) (fun π _ => hHs π))
  have hFLp : MemLp F 2 (configLaw g j) := memLp_finsetSum' _ (fun π _ => hHLp π)
  have hDF (p : Direction j) : derivative j F p =
      ∑ π : Equiv.Perm (Fin j), derivative j (H π) p := by
    funext X
    unfold derivative F
    rw [fderiv_sum (fun π _ => (hHs π).differentiable (by simp) X)]
    simp
  have hFD (p : Direction j) : MemLp (derivative j F p) 2 (configLaw g j) := by
    rw [hDF]
    exact memLp_finsetSum' _ (fun π _ => hHD π p)
  have hFt : tsupport F ⊆ allowed g r j univ := by
    have ht : tsupport F ⊆ ⋃ π : Equiv.Perm (Fin j), tsupport (H π) := by
      apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
      intro X hX
      by_contra hn
      have hz (π : Equiv.Perm (Fin j)) : H π X = 0 := by
        exact image_eq_zero_of_notMem_tsupport (fun h => hn (mem_iUnion.mpr ⟨π, h⟩))
      exact hX (by simp [F, hz])
    exact ht.trans (iUnion_subset fun π => hHt π)
  have hFp : periodic g j F := by
    cases g with
    | container U => trivial
    | torus L =>
      intro z X
      simp only [F, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro π _
      exact hp (fun i c => z (π i) c) (fun i => X (π i))
  have hFc : (match g with | .torus _ => True | .container _ => HasCompactSupport F) := by
    cases g with
    | torus L => trivial
    | container U =>
      exact HasCompactSupport.finset_sum (fun π _ =>
        hc.comp_isClosedEmbedding (OAI.HardSphere.permuteLift π).toHomeomorph.isClosedEmbedding)
  have hFb : symmetric j F := by
    intro τ X
    simp only [F, Finset.sum_apply]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π : Equiv.Perm (Fin j) => H π X)
  have hcore : hFLp.toLp F ∈ scalarCoreSubmodule g r j true := by
    refine ⟨(hFLp.toLp F, fun p => (hFD p).toLp _),
      ⟨F, hFs, hFp, ?_, hFt, fun _ => hFb, hFLp, hFD, rfl⟩, rfl⟩
    cases g <;> exact hFc
  have he : (∑ π : Equiv.Perm (Fin j), reindexScalar g j π (hLp.toLp f)) = hFLp.toLp F := by
    apply Lp.ext
    have hπ (π : Equiv.Perm (Fin j)) :
        reindexScalar g j π (hLp.toLp f) =ᵐ[configLaw g j] H π := (hHLp π).coeFn_toLp
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun π => reindexScalar g j π (hLp.toLp f)), ae_all_iff.mpr hπ, hFLp.coeFn_toLp]
      with X h1 h2 h3
    rw [h1, h3]
    simp only [F, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun π _ => h2 π)
  exact he.symm ▸ hcore

theorem symmetrizeScalar_core (g : Geometry) (r : ℝ) (j : ℕ)
    {f : Scalar g j} (hf : f ∈ Prod.fst '' smoothCore g r j univ false) :
    symmetrizeScalar g j f ∈ Prod.fst '' smoothCore g r j univ true := by
  rcases hf with ⟨u, hu, rfl⟩
  rw [symmetrizeScalar_apply]
  exact (scalarCoreSubmodule g r j true).smul_mem _ (sum_reindex_mem_symmetric_core g r j hu)

theorem symmetric_carrier_of_labelled (g : Geometry) (r : ℝ) (j : ℕ)
    {f : Scalar g j} (hf : f ∈ scalarCarrier g r j false)
    (hs : ∀ π : Equiv.Perm (Fin j),
      (fun X => f (fun i => X (π i))) =ᵐ[configLaw g j] f) :
    f ∈ scalarCarrier g r j true := by
  rw [scalarCarrier_eq_smooth_closure] at hf ⊢
  have h := map_mem_closure (symmetrizeScalar g j).continuous hf
    (fun u hu => symmetrizeScalar_core g r j hu)
  rwa [symmetrizeScalar_fixed g j f hs] at h

end SFLean.Full.W.THW018
