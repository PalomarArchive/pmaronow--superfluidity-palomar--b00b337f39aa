module

public import SFLean.W.ARM10.Transport
public import SFLean.W.NIX012.DistinguishedCompact

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM10
open SFLean.Full.Thermal.Energy

theorem donor_old_domain_iff (n : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    (V : OAI.HardSphere.Jet (n+1) L) :
    V ∈ SFLean.Full.Operators.oaiJetMap (F2OP007.scalarTransport (n+1) L) ''
        SFLean.Full.Normal.distinguishedDomain n L r ↔
      V ∈ OAI.HardSphere.dirichletDomain (n+1) L r ∧
      ∀ π : Equiv.Perm (Fin n),
        OAI.HardSphere.permutationPullback (SFLean.Full.Normal.fixFirst π) V.1 = V.1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨CC01.OldLabel.donor_mem_dirichlet hu, fun π => ?_⟩
    exact congrArg Prod.fst (CC01.OldLabel.donor_oldPullback_fixed hu π)
  · rintro ⟨hV, hsym⟩
    have hjet (π : Equiv.Perm (Fin n)) :
        OAI.HardSphere.permutationJet (SFLean.Full.Normal.fixFirst π) V = V :=
      OAI.HardSphere.dirichlet_scalar_injective
        (OAI.HardSphere.permutationJet_mem_domain _ hV) hV (hsym π)
    let c : ℂ := Fintype.card (Equiv.Perm (Fin n))
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact_mod_cast (Fintype.card_ne_zero (α := Equiv.Perm (Fin n)))
    have hsum : CC01.OldLabel.oldJetSum n L V = c • V := by
      simp only [CC01.OldLabel.oldJetSum, hjet, Finset.sum_const, Finset.card_univ]
      exact (Nat.cast_smul_eq_nsmul ℂ _ V).symm
    obtain ⟨w, hw, he⟩ := CC01.OldLabel.oldJetSum_mem_image hV
    refine ⟨c⁻¹ • w, ?_, ?_⟩
    · exact (NIX012.distinguishedFormSubmodule n L r).smul_mem c⁻¹ hw
    · have hmap : SFLean.Full.Operators.oaiJetMap (F2OP007.scalarTransport (n+1) L)
          (c⁻¹ • w) = c⁻¹ •
          SFLean.Full.Operators.oaiJetMap (F2OP007.scalarTransport (n+1) L) w := by
        apply Prod.ext
        · change F2OP007.scalarTransport (n+1) L (c⁻¹ • SFLean.Full.Operators.scalar w) = _
          exact map_smul (F2OP007.scalarTransport (n+1) L) _ _
        · funext p
          change F2OP007.scalarTransport (n+1) L
            (c⁻¹ • SFLean.Full.Operators.gradient w p) = _
          exact map_smul (F2OP007.scalarTransport (n+1) L) _ _
      rw [hmap, he, hsum, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem cellJet_domain_iff (n : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    (u : SFLean.Full.Operators.TorusJet (n+1) L) :
    cellJet (n+1) L u ∈ distinguishedDomain (.torus L) r n ↔
      u ∈ SFLean.Full.Normal.distinguishedDomain n L r := by
  have hj : THW003.jetTransport (n+1) L (cellJet (n+1) L u) =
      SFLean.Full.Operators.oaiJetMap (F2OP007.scalarTransport (n+1) L) u :=
    (THW003.jetTransport (n+1) L).apply_symm_apply _
  have hd : cellJet (n+1) L u ∈ formDomain (.torus L) r (n+1) univ false ↔
      SFLean.Full.Operators.oaiJetMap (F2OP007.scalarTransport (n+1) L) u ∈
        OAI.HardSphere.dirichletDomain (n+1) L r := by
    rw [← THW003.jetTransport_formDomain]
    constructor
    · intro h
      exact ⟨_, h, hj⟩
    · rintro ⟨v, hv, he⟩
      exact (THW003.jetTransport (n+1) L).injective (he.trans hj.symm) ▸ hv
  have hs (π : Equiv.Perm (Fin n)) :
      (fun Y => (cellJet (n+1) L u).1
        (Fin.cons (Y 0) (fun i => Fin.tail Y (π i)))) =ᵐ[configLaw (.torus L) (n+1)]
          (cellJet (n+1) L u).1 ↔
      OAI.HardSphere.permutationPullback (SFLean.Full.Normal.fixFirst π)
        (SFLean.Full.Operators.oaiJetMap (F2OP007.scalarTransport (n+1) L) u).1 =
        (SFLean.Full.Operators.oaiJetMap (F2OP007.scalarTransport (n+1) L) u).1 := by
    have he := transport_invariant_iff (n+1) L (cellJet (n+1) L u).1
      (SFLean.Full.Normal.fixFirst π)
    rw [← THW003.jetTransport_scalar, hj] at he
    have hp : (fun Y : Config (n+1) =>
        Fin.cons (Y 0) (fun i => Fin.tail Y (π i))) =
        fun Y i => Y (SFLean.Full.Normal.fixFirst π i) := by
      funext Y i
      refine Fin.cases ?_ (fun k => ?_) i <;>
        simp [SFLean.Full.Normal.fixFirst, Fin.tail]
    have hfun : (fun Y => (cellJet (n+1) L u).1
        (Fin.cons (Y 0) (fun i => Fin.tail Y (π i)))) =
        fun Y => (cellJet (n+1) L u).1 (fun i => Y (SFLean.Full.Normal.fixFirst π i)) :=
      congrArg (fun P : Config (n+1) → Config (n+1) =>
        fun Y => (cellJet (n+1) L u).1 (P Y)) hp
    rw [hfun]
    exact he
  change (_ ∧ _) ↔ _
  rw [hd]
  simp_rw [hs]
  rw [← donor_old_domain_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    exact (OPW003.jetHomeomorph (F2OP007.scalarTransport (n+1) L)).injective he ▸ hv
  · intro hu
    exact ⟨u, hu, rfl⟩

theorem cellJet_image_domain (n : ℕ) (L : OAI.HardSphere.Length) (r : ℝ) :
    cellJet (n+1) L '' SFLean.Full.Normal.distinguishedDomain n L r =
      distinguishedDomain (.torus L) r n := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (cellJet_domain_iff n L r v).mpr hv
  · intro hu
    refine ⟨(cellJet (n+1) L).symm u, ?_, (cellJet (n+1) L).apply_symm_apply u⟩
    apply (cellJet_domain_iff n L r _).mp
    simpa only [Homeomorph.apply_symm_apply] using hu

end SFLean.Full.W.ARM10
