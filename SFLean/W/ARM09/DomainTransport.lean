module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.F2OP007.FormTransport
public import SFLean.W.THW018.CarrierBasic

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM09
open SFLean.Full.Thermal.Energy

theorem symmetric_core_to_ground {j : ℕ} {L : OAI.HardSphere.Length} {r : ℝ}
    {u : Jet (.torus L) j} (hu : u ∈ smoothCore (.torus L) r j univ true) :
    THW003.jetTransport j L u ∈ OAI.HardSphere.groundFormSubmodule j L r := by
  have hul : u ∈ smoothCore (.torus L) r j univ false := by
    rcases hu with ⟨f, hs, hp, hc, ht, _, hf, hd, he⟩
    exact ⟨f, hs, hp, hc, ht, by simp, hf, hd, he⟩
  have hd : THW003.jetTransport j L u ∈ OAI.HardSphere.dirichletDomain j L r := by
    rw [← THW003.jetTransport_formDomain]
    exact ⟨u, subset_closure hul, rfl⟩
  refine OAI.HardSphere.mem_groundFormSubmodule.mpr ⟨hd, ?_⟩
  rcases hu with ⟨f, _, hp, _, _, hb, hf, _, rfl⟩
  let F := f ∘ OAI.HardSphere.representative j L
  have hF : MemLp F 2 (THW003.quotientLaw j L) :=
    hf.comp_measurePreserving (THW003.representative_preserving j L)
  have he : THW003.scalarTransport j L (hf.toLp f) = hF.toLp F :=
    THW003.scalarTransport_toLp_eq hf hF (THW003.periodic_descent hp)
  change OAI.HardSphere.bosonic (THW003.scalarTransport j L (hf.toLp f))
  rw [he]
  intro π
  filter_upwards [
    (OAI.HardSphere.measurePreserving_permute (L := L) π).quasiMeasurePreserving.ae_eq_comp
      hF.coeFn_toLp, hF.coeFn_toLp] with X hX hY
  exact hX.trans ((hb rfl π (OAI.HardSphere.representative j L X)).trans hY.symm)

theorem symmetric_test_to_core {j : ℕ} {L : OAI.HardSphere.Length} {r : ℝ}
    (D : OAI.HardSphere.SmoothTest j L r)
    (hD : ∀ (π : Equiv.Perm (Fin j)) X,
      D.toFun (OAI.HardSphere.permuteConfiguration π X) = D.toFun X) :
    ∃ u ∈ smoothCore (.torus L) r j univ true, THW003.jetTransport j L u = D.jet := by
  let f := D.toFun ∘ OAI.HardSphere.project j L
  have hper : periodic (.torus L) j f := by
    intro z X
    change D.toFun (OAI.HardSphere.project j L
      (fun i c => X i c + L.val * (z i c : ℝ))) = _
    rw [THW003.project_period]
    rfl
  have he (p : Direction j) : derivative j f p =
      OAI.HardSphere.coordDerivative j L D.toFun p ∘ OAI.HardSphere.project j L := by
    funext X
    exact (OAI.HardSphere.coordDerivative_project D.toFun p X).symm
  have hf : MemLp f 2 (configLaw (.torus L) j) :=
    D.memLp.comp_measurePreserving (THW003.project_preserving j L)
  have hd (p : Direction j) : MemLp (derivative j f p) 2 (configLaw (.torus L) j) := by
    rw [he]
    exact (D.partial_memLp p).comp_measurePreserving (THW003.project_preserving j L)
  refine ⟨(hf.toLp f, fun p => (hd p).toLp _), ?_, ?_⟩
  · refine ⟨f, D.smooth, hper, trivial, ?_, ?_, hf, hd, rfl⟩
    · intro X hX
      exact (THW003.allowed_project_iff j L r X).mpr
        (D.support_allowed ((tsupport_comp_subset_preimage D.toFun
          (OAI.HardSphere.continuous_project j L)) hX))
    · intro _ π X
      exact hD π (OAI.HardSphere.project j L X)
  · apply Prod.ext
    · exact THW003.scalarTransport_toLp_eq hf D.memLp (fun _ => rfl)
    · funext p
      exact THW003.scalarTransport_toLp_eq (hd p) (D.partial_memLp p)
        (fun X => (congrFun (he p) X).symm)

theorem symmetric_domain_transport (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ) :
    THW003.jetTransport j L '' formDomain (.torus L) r j univ true =
      (OAI.HardSphere.groundFormSubmodule j L r : Set _) := by
  change (THW003.jetTransport j L).toHomeomorph ''
    closure (smoothCore (.torus L) r j univ true) = _
  rw [(THW003.jetTransport j L).toHomeomorph.image_closure]
  apply Subset.antisymm
  · exact closure_minimal (by rintro _ ⟨u, hu, rfl⟩; exact symmetric_core_to_ground hu)
      (OPW003.isClosed_groundForm j L r)
  · rw [← OPW003.closure_symmetricTestJets]
    apply closure_mono
    rintro _ ⟨D, hD, rfl⟩
    exact symmetric_test_to_core D hD

def scalarEquiv (j : ℕ) (L : OAI.HardSphere.Length) :
    Scalar (.torus L) j ≃ₗᵢ[ℂ] SFLean.Full.Operators.TorusL2 j L :=
  (THW003.scalarTransport j L).trans (F2OP007.scalarTransport j L).symm

def jetMap (j : ℕ) (L : OAI.HardSphere.Length) :
    Jet (.torus L) j →ₗ[ℂ] SFLean.Full.Operators.TorusJet j L where
  toFun u := SFLean.Full.Operators.makeJet (scalarEquiv j L u.1)
    (fun p => scalarEquiv j L (u.2 p))
  map_add' u v := by
    apply PiLp.ext
    intro p
    cases p <;> exact map_add (scalarEquiv j L) _ _
  map_smul' c u := by
    apply PiLp.ext
    intro p
    cases p <;> exact map_smul (scalarEquiv j L) _ _

theorem donor_jetMap (j : ℕ) (L : OAI.HardSphere.Length) (u : Jet (.torus L) j) :
    SFLean.Full.Operators.oaiJetMap (F2OP007.scalarTransport j L) (jetMap j L u) =
      THW003.jetTransport j L u := by
  apply Prod.ext
  · exact (F2OP007.scalarTransport j L).apply_symm_apply _
  · funext p
    exact (F2OP007.scalarTransport j L).apply_symm_apply _

theorem jetMap_injective (j : ℕ) (L : OAI.HardSphere.Length) :
    Function.Injective (jetMap j L) := by
  intro u v huv
  apply (THW003.jetTransport j L).injective
  rw [← donor_jetMap, ← donor_jetMap, huv]

theorem jetMap_domain (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ) :
    jetMap j L '' formDomain (.torus L) r j univ true =
      SFLean.Full.Operators.torusFormDomain j L r := by
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    have hd : SFLean.Full.Operators.oaiJetMap (F2OP007.scalarTransport j L) (jetMap j L u) ∈
        (OAI.HardSphere.groundFormSubmodule j L r : Set _) := by
      rw [donor_jetMap, ← symmetric_domain_transport]
      exact ⟨u, hu, rfl⟩
    rw [← F2OP007.donorJet_domain] at hd
    obtain ⟨v, hv, he⟩ := hd
    exact (OPW003.jetHomeomorph (F2OP007.scalarTransport j L)).injective he ▸ hv
  · intro v hv
    have hd : SFLean.Full.Operators.oaiJetMap (F2OP007.scalarTransport j L) v ∈
        (OAI.HardSphere.groundFormSubmodule j L r : Set _) := by
      rw [← F2OP007.donorJet_domain]
      exact ⟨v, hv, rfl⟩
    rw [← symmetric_domain_transport] at hd
    obtain ⟨u, hu, he⟩ := hd
    refine ⟨u, hu, ?_⟩
    apply (OPW003.jetHomeomorph (F2OP007.scalarTransport j L)).injective
    exact (donor_jetMap j L u).trans he

theorem jetMap_scalar_norm (j : ℕ) (L : OAI.HardSphere.Length) (u : Jet (.torus L) j) :
    ‖SFLean.Full.Operators.scalar (jetMap j L u)‖ = ‖u.1‖ :=
  (scalarEquiv j L).norm_map _

theorem jetMap_kinetic (j : ℕ) (L : OAI.HardSphere.Length) (u : Jet (.torus L) j) :
    SFLean.Full.Operators.kinetic (jetMap j L u) = kinetic u := by
  change (∑ p, ‖scalarEquiv j L (u.2 p)‖ ^ 2) = _
  simp only [LinearIsometryEquiv.norm_map, kinetic]

end SFLean.Full.W.ARM09
