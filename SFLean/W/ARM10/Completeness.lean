module

public import SFLean.W.ARM10.Domain

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM10
open SFLean.Full.Thermal.Energy

theorem normal_scalar_span (n : ℕ) (L : OAI.HardSphere.Length) (r : ℝ) :
    (Submodule.span ℂ (SFLean.Full.Operators.scalar ''
      SFLean.Full.Normal.distinguishedDomain n L r) :
      Set (SFLean.Full.Operators.TorusL2 (n+1) L)) =
      SFLean.Full.Operators.scalar '' SFLean.Full.Normal.distinguishedDomain n L r := by
  let P := (PiLp.proj (𝕜 := ℂ) 2
    (fun _ : Option (SFLean.Full.Operators.Direction (n+1)) =>
      SFLean.Full.Operators.TorusL2 (n+1) L) none).toLinearMap
  let S := (NIX012.distinguishedFormSubmodule n L r).map P
  have hS : (S : Set (SFLean.Full.Operators.TorusL2 (n+1) L)) =
      SFLean.Full.Operators.scalar '' SFLean.Full.Normal.distinguishedDomain n L r := rfl
  rw [← hS, Submodule.span_eq]

theorem isometry_image_span {H G : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (e : H ≃ₗᵢ[ℂ] G) (s : Set H) :
    e '' (Submodule.span ℂ s : Set H) = (Submodule.span ℂ (e '' s) : Set G) := by
  change ((Submodule.span ℂ s).map e.toLinearEquiv.toLinearMap : Set G) = _
  rw [Submodule.map_span]
  rfl

theorem cellJet_complete (n : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    (v : ℕ → SFLean.Full.Operators.TorusJet (n+1) L)
    (h : (Submodule.span ℂ (range (fun k => SFLean.Full.Operators.scalar (v k)))).topologicalClosure =
      SFLean.Full.Operators.physicalSpace (SFLean.Full.Normal.distinguishedDomain n L r)) :
    closure (Submodule.span ℂ (range (fun k => (cellJet (n+1) L (v k)).1)) :
      Set (Scalar (.torus L) (n+1))) =
      closure (Prod.fst '' distinguishedDomain (.torus L) r n) := by
  have hn : closure (Submodule.span ℂ (range (fun k => SFLean.Full.Operators.scalar (v k))) :
      Set (SFLean.Full.Operators.TorusL2 (n+1) L)) =
      closure (SFLean.Full.Operators.scalar '' SFLean.Full.Normal.distinguishedDomain n L r) := by
    have hc := congrArg (fun S : Submodule ℂ (SFLean.Full.Operators.TorusL2 (n+1) L) =>
      (S : Set (SFLean.Full.Operators.TorusL2 (n+1) L))) h
    change closure (Submodule.span ℂ (range (fun k => SFLean.Full.Operators.scalar (v k))) :
      Set (SFLean.Full.Operators.TorusL2 (n+1) L)) =
      closure (Submodule.span ℂ (SFLean.Full.Operators.scalar ''
        SFLean.Full.Normal.distinguishedDomain n L r) : Set _) at hc
    rw [normal_scalar_span] at hc
    exact hc
  have hi : Prod.fst '' distinguishedDomain (.torus L) r n =
      cellScalar (n+1) L ''
        (SFLean.Full.Operators.scalar '' SFLean.Full.Normal.distinguishedDomain n L r) := by
    rw [← cellJet_image_domain, image_image, image_image]
    rfl
  have hr : range (fun k => (cellJet (n+1) L (v k)).1) =
      cellScalar (n+1) L '' range (fun k => SFLean.Full.Operators.scalar (v k)) := by
    rw [← range_comp']
    rfl
  have hc (s : Set (SFLean.Full.Operators.TorusL2 (n+1) L)) :
      cellScalar (n+1) L '' closure s = closure (cellScalar (n+1) L '' s) := by
    simpa only [LinearIsometryEquiv.coe_toHomeomorph] using
      (cellScalar (n+1) L).toHomeomorph.image_closure s
  rw [hr, ← isometry_image_span, ← hc, hn, hc, ← hi]

theorem nonzero_allowed_nonempty (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    (h : nonzeroSector (.torus L) r j) :
    (SFLean.Full.Operators.torusAllowed j L r).Nonempty := by
  by_contra hn
  have hempty : allowed (.torus L) r j univ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro X hX
    apply hn
    refine ⟨OAI.HardSphere.project j L X, ?_⟩
    rw [SFLean.Full.Operators.oaiAllowedEquality]
    exact (THW003.allowed_project_iff j L r X).mp hX
  obtain ⟨u, hu, hnorm⟩ := h
  have hz : u.1 = 0 := by
    apply closure_minimal (t := {v : Jet (.torus L) j | v.1 = 0}) ?_
      (isClosed_eq continuous_fst continuous_const) hu
    rintro v ⟨f, _, _, _, hf, _, hLp, hd, rfl⟩
    have hf0 : f = 0 := tsupport_eq_empty_iff.mp
      (subset_empty_iff.mp (hempty ▸ hf))
    subst f
    exact hLp.toLp_zero
  simp [hz] at hnorm

end SFLean.Full.W.ARM10
