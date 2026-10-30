module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.CC01.OldLabel.DonorDomain

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM10
open SFLean.Full.Thermal.Energy

theorem transport_ae (j : ℕ) (L : OAI.HardSphere.Length)
    (f : Scalar (.torus L) j) :
    THW003.scalarTransport j L f =ᵐ[THW003.quotientLaw j L]
      f ∘ OAI.HardSphere.representative j L :=
  Lp.coeFn_compMeasurePreserving f (THW003.representative_preserving j L)

theorem transport_project_ae (j : ℕ) (L : OAI.HardSphere.Length)
    (f : Scalar (.torus L) j) :
    (THW003.scalarTransport j L f) ∘ OAI.HardSphere.project j L
      =ᵐ[configLaw (.torus L) j] f := by
  filter_upwards [(THW003.project_preserving j L).quasiMeasurePreserving.ae_eq_comp
    (transport_ae j L f), THW003.representative_project_ae j L] with X h hX
  exact h.trans (congrArg f hX)

theorem transport_invariant_iff (j : ℕ) (L : OAI.HardSphere.Length)
    (f : Scalar (.torus L) j) (σ : Equiv.Perm (Fin j)) :
    (fun X => f (fun i => X (σ i))) =ᵐ[configLaw (.torus L) j] f ↔
      OAI.HardSphere.permutationPullback σ (THW003.scalarTransport j L f) =
        THW003.scalarTransport j L f := by
  have hp := Lp.coeFn_compMeasurePreserving (THW003.scalarTransport j L f)
    (OAI.HardSphere.measurePreserving_permute σ)
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [hp, transport_ae j L f,
      (OAI.HardSphere.measurePreserving_permute σ).quasiMeasurePreserving.ae_eq_comp
        (transport_ae j L f),
      (THW003.representative_preserving j L).quasiMeasurePreserving.ae h] with X h₁ h₂ h₃ h₄
    exact h₁.trans (h₃.trans (h₄.trans h₂.symm))
  · intro h
    have hi := hp.symm
    change (fun X => THW003.scalarTransport j L f
      (OAI.HardSphere.permuteConfiguration σ X)) =ᵐ[THW003.quotientLaw j L]
      OAI.HardSphere.permutationPullback σ (THW003.scalarTransport j L f) at hi
    rw [h] at hi
    have hcell := (THW003.project_preserving j L).quasiMeasurePreserving.ae hi
    have hperm := ((OAI.HardSphere.measurePreserving_permute σ).comp
      (THW003.project_preserving j L)).quasiMeasurePreserving.ae (transport_ae j L f)
    filter_upwards [hcell, transport_project_ae j L f,
      hperm, THW003.representative_project_ae j L] with X h₁ h₂ h₃ h₄
    have hr : OAI.HardSphere.representative j L
        (OAI.HardSphere.permuteConfiguration σ (OAI.HardSphere.project j L X)) =
          (fun i => X (σ i)) :=
      congrArg (fun Y => fun i => Y (σ i)) h₄
    exact (congrArg f hr).symm.trans (h₃.symm.trans (h₁.trans h₂))

def cellScalar (j : ℕ) (L : OAI.HardSphere.Length) :
    SFLean.Full.Operators.TorusL2 j L ≃ₗᵢ[ℂ] Scalar (.torus L) j :=
  (F2OP007.scalarTransport j L).trans (THW003.scalarTransport j L).symm

def cellJet (j : ℕ) (L : OAI.HardSphere.Length) :
    SFLean.Full.Operators.TorusJet j L ≃ₜ Jet (.torus L) j :=
  (OPW003.jetHomeomorph (F2OP007.scalarTransport j L)).trans
    (THW003.jetTransport j L).toHomeomorph.symm

theorem cellJet_scalar (j : ℕ) (L : OAI.HardSphere.Length)
    (u : SFLean.Full.Operators.TorusJet j L) :
    (cellJet j L u).1 = cellScalar j L (SFLean.Full.Operators.scalar u) := rfl

theorem cellJet_pair (j : ℕ) (L : OAI.HardSphere.Length)
    (u v : SFLean.Full.Operators.TorusJet j L) :
    formPair (fun _ => 0) (cellJet j L u) (cellJet j L v) =
      SFLean.Full.Operators.kineticPair u v := by
  simp only [formPair, particleSum, Finset.sum_const_zero, Complex.ofReal_zero,
    zero_mul, integral_zero, sub_zero]
  apply Finset.sum_congr rfl
  intro p _
  exact (cellScalar j L).inner_map_map _ _

end SFLean.Full.W.ARM10
