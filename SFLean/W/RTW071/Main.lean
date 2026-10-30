module

public import SFLean.W.RTW071.DetourSupport
public import SFLean.W.RTW071.Refinement

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW071

theorem winding_endpoint_projection (K : ℕ) (ω : WindingSeed K) :
    project K (windingBase K ω 0) = project K (windingBase K ω K) := by
  apply congrArg Cell.mk
  funext i
  fin_cases i <;> simp [project, windingBase, intCoord_ofInt, position]

theorem winding_endpoint_ne {K : ℕ} (hK : 0 < K) (ω : WindingSeed K) :
    windingBase K ω 0 ≠ windingBase K ω K := by
  intro h
  have h0 := congrArg (fun x => intCoord x 0) h
  have he : (0 : ℤ) = K := by
    simpa only [windingBase, intCoord_ofInt, Matrix.cons_val_zero, Nat.cast_zero] using h0
  omega

theorem lifted_met_component {K : ℕ} (hK : 2 < K) {B : Set (Cell K)}
    {P : List (Cell K)} {C : Set (Cell K)} {D : Set Vertex}
    (hC : C ∈ metComponents B P) (hD : isComponent 1 (project K ⁻¹' C) D) :
    isComponent 1 (project K ⁻¹' B) D := by
  obtain ⟨a, _, haB, ha⟩ := mem_metComponents_iff.mp hC
  rcases hD with ⟨x, hx, rfl⟩
  have hxB : project K x ∈ B := by
    apply component_subset B a
    rwa [ha]
  have hroot : component 1 B (project K x) = C := by
    have hx' : project K x ∈ component 1 B a := by rwa [ha]
    exact (component_eq_of_mem hx').trans ha
  refine ⟨x, hxB, ?_⟩
  rw [← hroot]
  exact lift_field_component_eq hK hxB

theorem WindingDetourSupportStatement_holds :
    SFLean.Full.Routes.WindingDetourSupportStatement := by
  intro K hK B ω hpass
  let a := windingBase K ω 0
  let b := windingBase K ω K
  let W := windingLift K ω
  have hK2 : 2 < K := by omega
  have hp : pathIn Set.univ a b W := segment_path K (windingBase K ω)
  have hproj : project K a = project K b := winding_endpoint_projection K ω
  have hne : a ≠ b := winding_endpoint_ne (by omega) ω
  have hnom : ∀ x ∈ W, project K x ∈ winding K ω :=
    project_arc_mem hp.2.1 hp.2.2.1 hne hproj
  let Cs : Set (Set Vertex) := {D | ∃ C ∈ metComponents B (winding K ω),
    isComponent 1 (project K ⁻¹' C) D}
  have hCs : ∀ D ∈ Cs, isComponent 1 (project K ⁻¹' B) D ∧ D.Finite ∧
      a ∈ exterior D ∧ b ∈ exterior D := by
    intro D hD
    obtain ⟨C, hC, hcD⟩ := hD
    obtain ⟨hfin, hsmall⟩ := hpass.1 C hC
    have hcard : C.ncard < K := hsmall.trans_le (Nat.div_le_self K 20)
    have hDfin : D.Finite := by
      rcases hcD with ⟨x, _, rfl⟩
      exact finite_lift_component hK2 hfin hcard x
    have hfill := hpass.2 C hC D hcD
    have hext : ∀ u : Vertex, project K u = project K a → u ∈ exterior D := by
      intro u hu
      by_contra h
      apply hfill
      exact ⟨u, h, hu⟩
    exact ⟨lifted_met_component hK2 hC hcD, hDfin, hext a rfl, hext b hproj.symm⟩
  have hbad : ∀ x ∈ W, x ∈ project K ⁻¹' B →
      component 1 (project K ⁻¹' B) x ∈ Cs := by
    intro x hx hxB
    refine ⟨component 1 B (project K x), component_mem_metComponents (hnom x hx) hxB, ?_⟩
    exact ⟨x, reaches_refl hxB, (lift_field_component_eq hK2 hxB).symm⟩
  have hs := iterate_detour_support hp.1 hp.2.1 hp.2.2.1 Cs hCs hbad W.length
  intro z hz
  change z ∈ ((detour (project K ⁻¹' B) W).dropLast).map (project K) at hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  have hxdet : x ∈ (spliceStep (project K ⁻¹' B))^[W.length] W :=
    List.mem_of_mem_dropLast hx
  rcases hs.2.2.2 x hxdet with hx | ⟨D, hD, hx⟩
  · exact Or.inl (hnom x hx)
  · obtain ⟨C, hC, hcD⟩ := hD
    exact Or.inr ⟨C, hC, D, hcD, x, hx, rfl⟩

end SFLean.Full.W.RTW071
