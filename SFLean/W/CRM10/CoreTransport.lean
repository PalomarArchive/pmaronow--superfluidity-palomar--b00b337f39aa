module

public import SFLean.W.CRM10.JetTransport

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CRM10
open SFLean.Full.Thermal.Energy

theorem scalarEquiv_comp_flat (U : Set Point) (j : ℕ)
    (F : Operators.Ambient j → ℂ) (hf : MemLp F 2 (Operators.ambientLaw j)) :
    scalarEquiv U j ((hf.comp_measurePreserving (flat_preserving U j)).toLp
      (F ∘ flatEquiv j)) = hf.toLp F := by
  rw [scalarEquiv_toLp]
  apply MemLp.toLp_congr
  exact Filter.Eventually.of_forall fun X => congrArg F ((flatEquiv j).apply_symm_apply X)

theorem core_forward (U : Set Point) (r : ℝ) (j : ℕ)
    {u : Jet (.container U) j} (hu : u ∈ smoothCore (.container U) r j univ true) :
    jetEquiv U j u ∈ Operators.containerSmoothJets j (WithLp.ofLp ⁻¹' U) r := by
  rcases hu with ⟨f, hs, _, hc, ht, hsym, hf, hd, rfl⟩
  let F := f ∘ (flatEquiv j).symm
  have hF : MemLp F 2 (Operators.ambientLaw j) :=
    hf.comp_measurePreserving (unflat_preserving U j)
  have hD (p : Direction j) :
      MemLp (Operators.ambientDerivative j F p) 2 (Operators.ambientLaw j) := by
    rw [derivative_unflat hs p]
    exact (hd p).comp_measurePreserving (unflat_preserving U j)
  refine ⟨F, hs.comp (flatEquiv j).symm.contDiff,
    hc.comp_homeomorph (flatEquiv j).symm.toHomeomorph, ?_, ?_, hF, hD, ?_⟩
  · intro X hX
    have h := ht (tsupport_comp_subset_preimage f (flatEquiv j).symm.continuous hX)
    have hh := (allowed_flat U r j ((flatEquiv j).symm X)).mpr h
    simpa only [(flatEquiv j).apply_symm_apply] using hh
  · intro π X
    exact hsym rfl π ((flatEquiv j).symm X)
  · apply PiLp.ext
    intro p
    cases p with
    | none => exact scalarEquiv_toLp U j f hf
    | some p =>
      change scalarEquiv U j ((hd p).toLp _) = (hD p).toLp _
      rw [scalarEquiv_toLp]
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall fun X =>
        (congrFun (derivative_unflat hs p) X).symm

theorem core_backward (U : Set Point) (r : ℝ) (j : ℕ)
    {u : Operators.ContainerJet j}
    (hu : u ∈ Operators.containerSmoothJets j (WithLp.ofLp ⁻¹' U) r) :
    ∃ v ∈ smoothCore (.container U) r j univ true, jetEquiv U j v = u := by
  rcases hu with ⟨F, hs, hc, ht, hsym, hf, hd, rfl⟩
  let f := F ∘ flatEquiv j
  have hF : MemLp f 2 (configLaw (.container U) j) :=
    hf.comp_measurePreserving (flat_preserving U j)
  have hD (p : Direction j) :
      MemLp (derivative j f p) 2 (configLaw (.container U) j) := by
    rw [derivative_flat hs p]
    exact (hd p).comp_measurePreserving (flat_preserving U j)
  refine ⟨(hF.toLp f, fun p => (hD p).toLp _), ?_, ?_⟩
  · refine ⟨f, hs.comp (flatEquiv j).contDiff, trivial,
      hc.comp_homeomorph (flatEquiv j).toHomeomorph, ?_, ?_, hF, hD, rfl⟩
    · intro X hX
      exact (allowed_flat U r j X).mp
        (ht (tsupport_comp_subset_preimage F (flatEquiv j).continuous hX))
    · intro _ π X
      exact hsym π (flatEquiv j X)
  · apply PiLp.ext
    intro p
    cases p with
    | none => exact scalarEquiv_comp_flat U j F hf
    | some p =>
      change scalarEquiv U j ((hD p).toLp _) = (hd p).toLp _
      have he : (hD p).toLp (derivative j f p) =
          ((hd p).comp_measurePreserving (flat_preserving U j)).toLp
            (Operators.ambientDerivative j F p ∘ flatEquiv j) := by
        apply MemLp.toLp_congr
        exact Filter.Eventually.of_forall (congrFun (derivative_flat hs p))
      rw [he]
      exact scalarEquiv_comp_flat U j _ (hd p)

theorem symmetric_domain_transport (U : Set Point) (r : ℝ) (j : ℕ) :
    jetEquiv U j '' formDomain (.container U) r j univ true =
      Operators.containerFormDomain j (WithLp.ofLp ⁻¹' U) r := by
  change (jetEquiv U j).toHomeomorph ''
    closure (smoothCore (.container U) r j univ true) = _
  rw [(jetEquiv U j).toHomeomorph.image_closure]
  apply congrArg closure
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact core_forward U r j hv
  · intro u hu
    exact core_backward U r j hu

end SFLean.Full.W.CRM10
