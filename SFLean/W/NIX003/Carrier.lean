module

public import SFLean.W.NIX003.Analysis

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX003
open SFLean.Full.Operators SFLean.Full.Normal

theorem allowed_isOpen (n : ℕ) (L : Length) (a : ℝ) : IsOpen (torusAllowed n L a) := by
  simp only [torusAllowed, setOf_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_
  apply isOpen_lt continuous_const
  unfold torusDistance
  fun_prop

theorem oldPermute_measurePreserving {n : ℕ} {L : Length}
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (oldPermute (L := L) σ)
      (torusLaw (n + 1) L) (torusLaw (n + 1) L) := by
  letI := singleLaw_finite L
  letI := SFLean.Full.W.OPW009.torusLaw_finite n L
  have h := (insert_measurePreserving n L).comp
    (((SFLean.Full.W.OPW009.torusPermute_measurePreserving (L := L) σ).prod
      (MeasurePreserving.id (singleLaw L))).comp (split_measurePreserving n L))
  exact h

def oldPullback {n : ℕ} {L : Length} (σ : Equiv.Perm (Fin n)) :
    TorusL2 (n + 1) L →L[ℂ] TorusL2 (n + 1) L :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (oldPermute_measurePreserving σ)).toContinuousLinearMap

theorem oldPullback_ae {n : ℕ} {L : Length} (σ : Equiv.Perm (Fin n))
    (f : TorusL2 (n + 1) L) :
    oldPullback σ f =ᵐ[torusLaw (n + 1) L] fun Z => f (oldPermute σ Z) :=
  Lp.coeFn_compMeasurePreserving f (oldPermute_measurePreserving σ)

def distinguishedPhysicalModule (n : ℕ) (L : Length) (a : ℝ) :
    Submodule ℂ (TorusL2 (n + 1) L) :=
  (SFLean.Full.W.OPW009.outsideMultiplier (n + 1) L a (allowed_isOpen _ _ _)).ker ⊓
    ⨅ σ : Equiv.Perm (Fin n), (oldPullback (L := L) σ -
      ContinuousLinearMap.id ℂ (TorusL2 (n + 1) L)).ker

theorem mem_distinguishedPhysicalModule {n : ℕ} {L : Length} {a : ℝ}
    (f : TorusL2 (n + 1) L) :
    f ∈ distinguishedPhysicalModule n L a ↔
      (∀ᵐ Z ∂torusLaw (n + 1) L, Z ∉ torusAllowed (n + 1) L a → f Z = 0) ∧
      ∀ σ : Equiv.Perm (Fin n),
        (fun Z => f (oldPermute σ Z)) =ᵐ[torusLaw (n + 1) L] f := by
  simp only [distinguishedPhysicalModule, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker]
  change (SFLean.Full.W.OPW009.outsideMultiplier (n + 1) L a (allowed_isOpen _ _ _) f = 0 ∧
    ∀ σ : Equiv.Perm (Fin n), oldPullback σ f - f = 0) ↔ _
  simp only [sub_eq_zero, SFLean.Full.W.OPW009.outsideMultiplier_eq_zero_iff]
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨hs, fun σ => ?_⟩
    have hc := oldPullback_ae σ f
    rw [hf σ] at hc
    exact hc.symm
  · rintro ⟨hs, hf⟩
    exact ⟨hs, fun σ => Lp.ext ((oldPullback_ae σ f).trans (hf σ))⟩

theorem distinguishedPhysicalModule_isClosed (n : ℕ) (L : Length) (a : ℝ) :
    IsClosed (distinguishedPhysicalModule n L a : Set (TorusL2 (n + 1) L)) := by
  simp only [distinguishedPhysicalModule, Submodule.coe_inf, Submodule.coe_iInf]
  exact (SFLean.Full.W.OPW009.outsideMultiplier (n + 1) L a
    (allowed_isOpen _ _ _)).isClosed_ker.inter
    (isClosed_iInter fun σ =>
      (oldPullback (L := L) σ - ContinuousLinearMap.id ℂ (TorusL2 (n + 1) L)).isClosed_ker)

theorem distinguished_smooth_scalar {n : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet (n + 1) L} (hu : u ∈ distinguishedSmoothJets n L a) :
    scalar u ∈ distinguishedPhysicalModule n L a := by
  rcases hu with ⟨f, _, _, hs, hsym, hf, hg, rfl⟩
  apply (mem_distinguishedPhysicalModule _).mpr
  change (∀ᵐ Z ∂torusLaw (n + 1) L,
    Z ∉ torusAllowed (n + 1) L a → hf.toLp f Z = 0) ∧ _
  constructor
  · filter_upwards [hf.coeFn_toLp] with Z hZ
    intro hout
    rw [hZ]
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hout (hs hmem))
  · intro σ
    filter_upwards [hf.coeFn_toLp,
      (oldPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp]
      with Z hZ hp
    exact hp.trans ((hsym σ Z).trans hZ.symm)

theorem distinguishedSpace_subset {n : ℕ} {L : Length} {a : ℝ} :
    physicalSpace (distinguishedDomain n L a) ≤ distinguishedPhysicalModule n L a := by
  have hd : distinguishedDomain n L a ⊆
      (scalar : TorusJet (n + 1) L → TorusL2 (n + 1) L) ⁻¹'
        (distinguishedPhysicalModule n L a : Set _) :=
    closure_minimal (fun _ hu => distinguished_smooth_scalar hu)
      ((distinguishedPhysicalModule_isClosed n L a).preimage
        SFLean.Full.W.OPW009.scalar_continuous)
  apply Submodule.topologicalClosure_minimal _ _
    (distinguishedPhysicalModule_isClosed n L a)
  apply Submodule.span_le.mpr
  rintro f ⟨u, hu, rfl⟩
  exact hd hu

end SFLean.Full.W.NIX003
