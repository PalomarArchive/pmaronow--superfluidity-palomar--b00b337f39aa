module

public import SFLean.W.CFD04.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD04
open SFLean.Full.Contrib.CFD SFLean.Full.Thermal.Energy

theorem scalarTransport_toLp (U : Set Defs.Paths.R3) (j : ℕ) (f : Config j → ℂ)
    (hf : MemLp f 2 (configLaw (.container (pointEquiv ⁻¹' U)) j)) :
    scalarTransport U j (hf.toLp f) =
      (hf.comp_measurePreserving (coordinates_preserving j)).toLp (f ∘ coordinates j) := rfl

theorem smoothCore_forward (U : Set Defs.Paths.R3) (j : ℕ) (r : ℝ)
    (u : Jet (.container (pointEquiv ⁻¹' U)) j)
    (hu : u ∈ smoothCore (.container (pointEquiv ⁻¹' U)) r j univ true) :
    jetTransport U j u ∈ Operators.containerSmoothJets j U r := by
  rcases hu with ⟨f, hs, _, hc, hsupport, hsym, hf, hd, rfl⟩
  let F := f ∘ coordinates j
  have hF : MemLp F 2 (Operators.ambientLaw j) :=
    hf.comp_measurePreserving (coordinates_preserving j)
  have he (p : Direction j) : Operators.ambientDerivative j F p =
      derivative j f p ∘ coordinates j :=
    derivative_comp_coordinates j f (hs.differentiable (by simp)) p
  have hD (p : Direction j) :
      MemLp (Operators.ambientDerivative j F p) 2 (Operators.ambientLaw j) := by
    rw [he]
    exact (hd p).comp_measurePreserving (coordinates_preserving j)
  refine ⟨F, hs.comp (coordinates j).contDiff, hc.comp_homeomorph
    (coordinates j).toHomeomorph, ?_, ?_, hF, hD, ?_⟩
  · intro X hX
    exact (coordinates_allowed U j r X).mp
      (hsupport (tsupport_comp_subset_preimage f (coordinates j).continuous hX))
  · intro π X
    exact hsym rfl π (coordinates j X)
  · apply PiLp.ext
    intro d
    cases d with
    | none => rfl
    | some p =>
      change scalarTransport U j ((hd p).toLp (derivative j f p)) =
        (hD p).toLp (Operators.ambientDerivative j F p)
      rw [scalarTransport_toLp]
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall fun X => (congrFun (he p) X).symm

theorem smoothCore_backward (U : Set Defs.Paths.R3) (j : ℕ) (r : ℝ)
    (v : Operators.ContainerJet j) (hv : v ∈ Operators.containerSmoothJets j U r) :
    ∃ u ∈ smoothCore (.container (pointEquiv ⁻¹' U)) r j univ true,
      jetTransport U j u = v := by
  rcases hv with ⟨F, hs, hc, hsupport, hsym, hF, hD, rfl⟩
  let f := F ∘ (coordinates j).symm
  have hf : MemLp f 2 (configLaw (.container (pointEquiv ⁻¹' U)) j) :=
    hF.comp_measurePreserving (coordinates_symm_preserving j)
  have he (p : Direction j) : derivative j f p =
      Operators.ambientDerivative j F p ∘ (coordinates j).symm :=
    derivative_comp_coordinates_symm j F (hs.differentiable (by simp)) p
  have hd (p : Direction j) :
      MemLp (derivative j f p) 2 (configLaw (.container (pointEquiv ⁻¹' U)) j) := by
    rw [he]
    exact (hD p).comp_measurePreserving (coordinates_symm_preserving j)
  let u : Jet (.container (pointEquiv ⁻¹' U)) j :=
    (hf.toLp f, fun p => (hd p).toLp (derivative j f p))
  refine ⟨u, ?_, ?_⟩
  · refine ⟨f, hs.comp (coordinates j).symm.contDiff, trivial,
      hc.comp_homeomorph (coordinates j).symm.toHomeomorph, ?_, ?_, hf, hd, rfl⟩
    · intro X hX
      have ha := hsupport
        (tsupport_comp_subset_preimage F (coordinates j).symm.continuous hX)
      have h := (coordinates_allowed U j r ((coordinates j).symm X)).mpr ha
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
    · intro _ π X
      exact hsym π ((coordinates j).symm X)
  · apply PiLp.ext
    intro d
    cases d with
    | none =>
      change scalarTransport U j (hf.toLp f) = hF.toLp F
      rw [scalarTransport_toLp]
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall fun X => congrArg F
        ((coordinates j).symm_apply_apply X)
    | some p =>
      change scalarTransport U j ((hd p).toLp (derivative j f p)) =
        (hD p).toLp (Operators.ambientDerivative j F p)
      rw [scalarTransport_toLp]
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall fun X => (congrFun (he p) (coordinates j X)).trans
        (congrArg (Operators.ambientDerivative j F p) ((coordinates j).symm_apply_apply X))

theorem jetTransport_smoothCore (U : Set Defs.Paths.R3) (j : ℕ) (r : ℝ) :
    jetTransport U j '' smoothCore (.container (pointEquiv ⁻¹' U)) r j univ true =
      Operators.containerSmoothJets j U r := by
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact smoothCore_forward U j r u hu
  · intro v hv
    exact smoothCore_backward U j r v hv

theorem jetTransport_formDomain (U : Set Defs.Paths.R3) (j : ℕ) (r : ℝ) :
    jetTransport U j '' formDomain (.container (pointEquiv ⁻¹' U)) r j univ true =
      Operators.containerFormDomain j U r := by
  unfold formDomain Operators.containerFormDomain
  exact ((jetTransport U j).toHomeomorph.image_closure _).trans
    (congrArg closure (jetTransport_smoothCore U j r))

theorem ContainerCoreStatement_holds : SFLean.Full.Contrib.CFD.ContainerCoreStatement := by
  intro U _ r j
  refine ⟨scalarTransport U j, jetTransport U j, ?_, scalarTransport_rep U j, ?_, ?_⟩
  · intro u
    exact ⟨jetTransport_scalar U j u, jetTransport_kinetic U j u⟩
  · intro u
    rw [← jetTransport_smoothCore U j r]
    exact ((jetTransport U j).injective.mem_set_image).symm
  · intro u
    rw [← jetTransport_formDomain U j r]
    exact ((jetTransport U j).injective.mem_set_image).symm

end SFLean.Full.W.CFD04
