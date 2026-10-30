module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.CC01.OldLabel.DonorDomain
public import SFLean.W.CC01.OldLabel.Solution

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM13
open SFLean.Full.Thermal.Energy

def oldConfig {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Config (n+1)) : Config (n+1) :=
  Fin.cons (X 0) (fun i => X (σ i).succ)

theorem representative_old {n : ℕ} (L : OAI.HardSphere.Length)
    (σ : Equiv.Perm (Fin n)) (X : OAI.HardSphere.Configuration (n+1) L) :
    OAI.HardSphere.representative (n+1) L (SFLean.Full.Normal.oldPermute σ X) =
      oldConfig σ (OAI.HardSphere.representative (n+1) L X) := by
  funext i c
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem scalarTransport_ae (j : ℕ) (L : OAI.HardSphere.Length)
    (f : Scalar (.torus L) j) :
    THW003.scalarTransport j L f =ᵐ[THW003.quotientLaw j L]
      f ∘ OAI.HardSphere.representative j L :=
  Lp.coeFn_compMeasurePreserving f (THW003.representative_preserving j L)

theorem old_invariant_transport {n : ℕ} {L : OAI.HardSphere.Length}
    (f : Scalar (.torus L) (n+1)) (σ : Equiv.Perm (Fin n))
    (hf : (fun X => f (oldConfig σ X)) =ᵐ[configLaw (.torus L) (n+1)] f) :
    OAI.HardSphere.permutationPullback (SFLean.Full.Normal.fixFirst σ)
      (THW003.scalarTransport (n+1) L f) = THW003.scalarTransport (n+1) L f := by
  let F := THW003.scalarTransport (n+1) L f
  have hp := Lp.coeFn_compMeasurePreserving F
    (OAI.HardSphere.measurePreserving_permute (SFLean.Full.Normal.fixFirst σ))
  have hc := (OAI.HardSphere.measurePreserving_permute
    (SFLean.Full.Normal.fixFirst σ)).quasiMeasurePreserving.ae_eq_comp
      (scalarTransport_ae (n+1) L f)
  have hi := (THW003.representative_preserving (n+1) L).quasiMeasurePreserving.ae_eq_comp hf
  apply Lp.ext
  filter_upwards [hp, hc, scalarTransport_ae (n+1) L f, hi] with X h1 h2 h3 h4
  change F (SFLean.Full.Operators.torusPermute (SFLean.Full.Normal.fixFirst σ) X) =
    (f ∘ OAI.HardSphere.representative (n+1) L)
      (SFLean.Full.Operators.torusPermute (SFLean.Full.Normal.fixFirst σ) X) at h2
  rw [SFLean.Full.Normal.fixFirst_permute, Function.comp_apply, representative_old] at h2
  apply h1.trans
  have he : OAI.HardSphere.permuteConfiguration (SFLean.Full.Normal.fixFirst σ) X =
      SFLean.Full.Normal.oldPermute σ X := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  change F (OAI.HardSphere.permuteConfiguration (SFLean.Full.Normal.fixFirst σ) X) = _
  rw [he]
  exact h2.trans (h4.trans h3.symm)

theorem distinguished_donor_fixed {n : ℕ} {L : OAI.HardSphere.Length} {r : ℝ}
    {u : Jet (.torus L) (n+1)} (hu : u ∈ distinguishedDomain (.torus L) r n)
    (σ : Equiv.Perm (Fin n)) :
    OAI.HardSphere.permutationJet (SFLean.Full.Normal.fixFirst σ)
      (THW003.jetTransport (n+1) L u) = THW003.jetTransport (n+1) L u := by
  have hd : THW003.jetTransport (n+1) L u ∈ OAI.HardSphere.dirichletDomain (n+1) L r := by
    rw [← THW003.jetTransport_formDomain]
    exact ⟨u, hu.1, rfl⟩
  apply OAI.HardSphere.dirichlet_scalar_injective
    (OAI.HardSphere.permutationJet_mem_domain _ hd) hd
  exact old_invariant_transport u.1 σ (hu.2 σ)

theorem oldConfig_preserving {n : ℕ} (L : OAI.HardSphere.Length)
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (oldConfig σ) (configLaw (.torus L) (n+1))
      (configLaw (.torus L) (n+1)) := by
  let : SigmaFinite (pointLaw (.torus L)) := by
    dsimp [pointLaw, realLaw]
    infer_instance
  change MeasurePreserving (oldConfig σ)
    (Measure.pi fun _ : Fin (n+1) => pointLaw (.torus L))
    (Measure.pi fun _ : Fin (n+1) => pointLaw (.torus L))
  convert measurePreserving_piCongrLeft (fun _ : Fin (n+1) => pointLaw (.torus L))
    (SFLean.Full.Normal.fixFirst σ).symm using 1
  funext X i
  simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [oldConfig, SFLean.Full.Normal.fixFirst]

theorem scalarTransport_project_ae (j : ℕ) (L : OAI.HardSphere.Length)
    (f : Scalar (.torus L) j) :
    (fun X => THW003.scalarTransport j L f (OAI.HardSphere.project j L X))
      =ᵐ[configLaw (.torus L) j] f := by
  have h := Lp.coeFn_compMeasurePreserving (THW003.scalarTransport j L f)
    (THW003.project_preserving j L)
  have he : Lp.compMeasurePreserving (OAI.HardSphere.project j L)
      (THW003.project_preserving j L) (THW003.scalarTransport j L f) = f :=
    THW003.scalar_roundtrip_cell j L f
  exact h.symm.trans (Eventually.of_forall fun X => congrArg (fun g => g X) he)

theorem old_invariant_of_transport {n : ℕ} {L : OAI.HardSphere.Length}
    (f : Scalar (.torus L) (n+1)) (σ : Equiv.Perm (Fin n))
    (hf : OAI.HardSphere.permutationPullback (SFLean.Full.Normal.fixFirst σ)
      (THW003.scalarTransport (n+1) L f) = THW003.scalarTransport (n+1) L f) :
    (fun X => f (oldConfig σ X)) =ᵐ[configLaw (.torus L) (n+1)] f := by
  have h := Lp.coeFn_compMeasurePreserving (THW003.scalarTransport (n+1) L f)
    (OAI.HardSphere.measurePreserving_permute (SFLean.Full.Normal.fixFirst σ))
  change OAI.HardSphere.permutationPullback (SFLean.Full.Normal.fixFirst σ)
    (THW003.scalarTransport (n+1) L f) =ᵐ[THW003.quotientLaw (n+1) L] _ at h
  rw [hf] at h
  have h' := (THW003.project_preserving (n+1) L).quasiMeasurePreserving.ae_eq_comp h
  have hc := (oldConfig_preserving L σ).quasiMeasurePreserving.ae_eq_comp
    (scalarTransport_project_ae (n+1) L f)
  filter_upwards [h', hc, scalarTransport_project_ae (n+1) L f] with X hi hc hX
  have he : OAI.HardSphere.permuteConfiguration (SFLean.Full.Normal.fixFirst σ)
      (OAI.HardSphere.project (n+1) L X) =
      OAI.HardSphere.project (n+1) L (oldConfig σ X) := by
    funext i c
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  dsimp only [Function.comp_apply] at hi hc
  rw [he] at hi
  exact hc.symm.trans (hi.symm.trans hX)

def normalDonorEquiv (j : ℕ) (L : OAI.HardSphere.Length) :
    SFLean.Full.Operators.TorusJet j L ≃L[ℂ] OAI.HardSphere.Jet j L where
  __ := (OPW003.jetHomeomorph (F2OP007.scalarTransport j L)).toEquiv
  map_add' := by
    intro u v
    apply Prod.ext
    · exact (F2OP007.scalarTransport j L).map_add _ _
    · funext p
      exact (F2OP007.scalarTransport j L).map_add _ _
  map_smul' := by
    intro c u
    apply Prod.ext
    · exact (F2OP007.scalarTransport j L).map_smul c _
    · funext p
      exact (F2OP007.scalarTransport j L).map_smul c _
  continuous_toFun := (OPW003.jetHomeomorph (F2OP007.scalarTransport j L)).continuous
  continuous_invFun := (OPW003.jetHomeomorph (F2OP007.scalarTransport j L)).symm.continuous

def normalJetEquiv (j : ℕ) (L : OAI.HardSphere.Length) :
    Jet (.torus L) j ≃L[ℂ] SFLean.Full.Operators.TorusJet j L :=
  (THW003.jetTransport j L).trans (normalDonorEquiv j L).symm

theorem normalJetEquiv_scalar_norm (j : ℕ) (L : OAI.HardSphere.Length)
    (u : Jet (.torus L) j) :
    ‖SFLean.Full.Operators.scalar (normalJetEquiv j L u)‖ = ‖u.1‖ := by
  change ‖(F2OP007.scalarTransport j L).symm (THW003.scalarTransport j L u.1)‖ = _
  simp only [LinearIsometryEquiv.norm_map]

theorem normalJetEquiv_energy (j : ℕ) (L : OAI.HardSphere.Length)
    (u : Jet (.torus L) j) :
    SFLean.Full.Operators.kinetic (normalJetEquiv j L u) = kinetic u := by
  change (∑ p : Direction j, ‖(F2OP007.scalarTransport j L).symm
    (THW003.scalarTransport j L (u.2 p))‖ ^ 2) = _
  simp only [LinearIsometryEquiv.norm_map, kinetic]

theorem normalJetEquiv_distinguishedDomain (n : ℕ) (L : OAI.HardSphere.Length) (r : ℝ) :
    normalJetEquiv (n+1) L '' distinguishedDomain (.torus L) r n =
      SFLean.Full.Normal.distinguishedDomain n L r := by
  let D := (NIX011.distinguishedSmoothSubmodule n L r).topologicalClosure
  have hD : (D : Set _) = SFLean.Full.Normal.distinguishedDomain n L r := rfl
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    let U := THW003.jetTransport (n+1) L u
    have hd : U ∈ OAI.HardSphere.dirichletDomain (n+1) L r := by
      rw [← THW003.jetTransport_formDomain]
      exact ⟨u, hu.1, rfl⟩
    obtain ⟨v, hv, he⟩ := CC01.OldLabel.oldJetSum_mem_image hd
    have hs : CC01.OldLabel.oldJetSum n L U =
        (Fintype.card (Equiv.Perm (Fin n)) : ℂ) • U := by
      simp only [CC01.OldLabel.oldJetSum, U, distinguished_donor_fixed hu,
        Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    have hv' : (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ • v ∈ D :=
      D.smul_mem _ (show v ∈ D from hv)
    have hvU : normalDonorEquiv (n+1) L
        ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ • v) = U := by
      rw [map_smul]
      change _ • SFLean.Full.Operators.oaiJetMap (F2OP007.scalarTransport (n+1) L) v = U
      rw [he, hs, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have heq : normalJetEquiv (n+1) L u =
        (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ • v := by
      apply (normalDonorEquiv (n+1) L).injective
      exact ((normalDonorEquiv (n+1) L).apply_symm_apply U).trans hvU.symm
    rw [heq]
    exact hv'
  · intro v hv
    let u := (normalJetEquiv (n+1) L).symm v
    have he : THW003.jetTransport (n+1) L u = normalDonorEquiv (n+1) L v := by
      exact (THW003.jetTransport (n+1) L).apply_symm_apply _
    refine ⟨u, ⟨?_, ?_⟩, (normalJetEquiv (n+1) L).apply_symm_apply v⟩
    · have hd := CC01.OldLabel.donor_mem_dirichlet hv
      change normalDonorEquiv (n+1) L v ∈ _ at hd
      rw [← he, ← THW003.jetTransport_formDomain] at hd
      obtain ⟨w, hw, hwU⟩ := hd
      exact (THW003.jetTransport (n+1) L).injective hwU ▸ hw
    · intro σ
      apply old_invariant_of_transport
      have hi := CC01.OldLabel.donor_oldPullback_fixed hv σ
      change OAI.HardSphere.permutationJet (SFLean.Full.Normal.fixFirst σ)
        (normalDonorEquiv (n+1) L v) = normalDonorEquiv (n+1) L v at hi
      rw [← he] at hi
      exact congrArg Prod.fst hi

end SFLean.Full.W.ARM13
