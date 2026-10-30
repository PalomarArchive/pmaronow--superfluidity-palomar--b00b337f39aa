module

public import SFLean.W.CCAL54.Transport

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CCAL54
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL
open SFLean.Full.Contrib.CCAL54

theorem jetTransport_core (j : ℕ) (U : Set SFLean.Full.Operators.R3) (r : ℝ)
    (boson : Bool) :
    jetTransport j '' smoothCore (.container (pointEquiv ⁻¹' U)) r j univ boson =
      euclideanSmoothCore j U r boson := by
  apply Subset.antisymm
  · rintro _ ⟨u, ⟨f, hs, _, hc, hz, hb, hf, hd, rfl⟩, rfl⟩
    let g := f ∘ (ambientEquiv j).symm
    have hg : MemLp g 2 (SFLean.Full.Operators.ambientLaw j) :=
      hf.comp_measurePreserving (ambient_symm_preserving j)
    have he (p : Direction j) : SFLean.Full.Operators.ambientDerivative j g p =
        derivative j f p ∘ (ambientEquiv j).symm :=
      funext (derivative_push j hs p)
    have hgd (p : Direction j) :
        MemLp (SFLean.Full.Operators.ambientDerivative j g p) 2
          (SFLean.Full.Operators.ambientLaw j) := by
      rw [he]
      exact (hd p).comp_measurePreserving (ambient_symm_preserving j)
    refine ⟨g, hs.comp (ambientEquiv j).symm.contDiff,
      hc.comp_homeomorph (ambientEquiv j).symm.toHomeomorph, ?_, ?_, hg, hgd, ?_⟩
    · intro Y hY
      have hX := hz (tsupport_comp_subset_preimage f (ambientEquiv j).symm.continuous hY)
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        (ambient_allowed j U r ((ambientEquiv j).symm Y)).mpr hX
    · intro h π Y
      change f ((ambientEquiv j).symm (SFLean.Full.Operators.ambientPermute π Y)) = _
      rw [ambient_symm_permute]
      exact hb h π _
    · apply PiLp.ext
      intro p
      cases p with
      | none => exact scalarTransport_toLp j hf hg
      | some p =>
        apply scalarTransport_toLp_eq j (hd p) (hgd p)
        intro Y
        exact (congrFun (he p) Y).symm
  · rintro v ⟨f, hs, hc, hz, hb, hf, hd, rfl⟩
    let g := f ∘ ambientEquiv j
    have hg : MemLp g 2 (configLaw (.container univ) j) :=
      hf.comp_measurePreserving (ambient_preserving j)
    have he (p : Direction j) : derivative j g p =
        SFLean.Full.Operators.ambientDerivative j f p ∘ ambientEquiv j :=
      funext (derivative_pull j hs p)
    have hgd (p : Direction j) : MemLp (derivative j g p) 2
        (configLaw (.container univ) j) := by
      rw [he]
      exact (hd p).comp_measurePreserving (ambient_preserving j)
    refine ⟨(hg.toLp g, fun p => (hgd p).toLp (derivative j g p)), ?_, ?_⟩
    · refine ⟨g, hs.comp (ambientEquiv j).contDiff, trivial,
        hc.comp_homeomorph (ambientEquiv j).toHomeomorph, ?_, ?_, hg, hgd, rfl⟩
      · intro X hX
        apply (ambient_allowed j U r X).mp
        exact hz (tsupport_comp_subset_preimage f (ambientEquiv j).continuous hX)
      · intro h π X
        change f (ambientEquiv j (fun i => X (π i))) = _
        rw [ambient_permute]
        exact hb h π _
    · apply PiLp.ext
      intro p
      cases p with
      | none =>
        apply scalarTransport_toLp_eq j hg hf
        intro Y
        exact congrArg f ((ambientEquiv j).apply_symm_apply Y)
      | some p =>
        apply scalarTransport_toLp_eq j (hgd p) (hd p)
        intro Y
        rw [he]
        exact congrArg (SFLean.Full.Operators.ambientDerivative j f p)
          ((ambientEquiv j).apply_symm_apply Y)

theorem jetTransport_domain (j : ℕ) (U : Set SFLean.Full.Operators.R3) (r : ℝ)
    (boson : Bool) :
    jetTransport j '' formDomain (.container (pointEquiv ⁻¹' U)) r j univ boson =
      euclideanFormDomain j U r boson := by
  let D : Set (Jet (.container univ) j) :=
    smoothCore (.container (pointEquiv ⁻¹' U)) r j univ boson
  change (jetTransport j).toHomeomorph '' closure D = _
  rw [(jetTransport j).toHomeomorph.image_closure]
  exact congrArg closure (jetTransport_core j U r boson)

theorem jetTransport_mem_domain (j : ℕ) (U : Set SFLean.Full.Operators.R3) (r : ℝ)
    (boson : Bool) (u : Jet (.container univ) j) :
    u ∈ formDomain (.container (pointEquiv ⁻¹' U)) r j univ boson ↔
      jetTransport j u ∈ euclideanFormDomain j U r boson := by
  rw [← jetTransport_domain]
  exact (jetTransport j).injective.mem_set_image.symm

theorem euclideanSmoothCore_true (j : ℕ) (U : Set SFLean.Full.Operators.R3) (r : ℝ) :
    euclideanSmoothCore j U r true = SFLean.Full.Operators.containerSmoothJets j U r := by
  simp only [euclideanSmoothCore, SFLean.Full.Operators.containerSmoothJets, true_implies]

theorem euclideanFormDomain_true (j : ℕ) (U : Set SFLean.Full.Operators.R3) (r : ℝ) :
    euclideanFormDomain j U r true = SFLean.Full.Operators.containerFormDomain j U r := by
  simp only [euclideanFormDomain, euclideanSmoothCore_true,
    SFLean.Full.Operators.containerFormDomain]

theorem ContainerJetDictionaryStatementV3_holds :
    SFLean.Full.Contrib.CCAL54.ContainerJetDictionaryStatementV3 := by
  intro U r j _ _
  refine ⟨scalarTransport j, jetTransport j, ?_, ?_⟩
  · intro u
    exact ⟨jetTransport_scalar j u, jetTransport_kinetic j u⟩
  · intro u
    rw [← euclideanFormDomain_true]
    exact jetTransport_mem_domain j U r true u

theorem LabelledContainerJetDictionaryStatementV3_holds :
    SFLean.Full.Contrib.CCAL54.LabelledContainerJetDictionaryStatementV3 := by
  intro U r j _ _
  refine ⟨scalarTransport j, jetTransport j, ?_, ?_⟩
  · intro u
    exact ⟨jetTransport_scalar j u, jetTransport_kinetic j u⟩
  · exact jetTransport_mem_domain j U r false

end SFLean.Full.W.CCAL54
