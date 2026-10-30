module

public import SFLean.Full.Routes.Fix.Recombinations
public import SFLean.Full.Routes.Fix.Reuse.RTW071.Dictionary

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.Routes.Fix

theorem windingEndpoint_eq_base (K : ℕ) (ω : WindingSeed K) :
    windingEndpoint K ω = windingBase K ω K := by
  apply congrArg Cell.mk
  funext i
  fin_cases i <;> simp [windingBase, intCoord, ofInt, position]

theorem windingLiftEndpoints_v2 : WindingLiftEndpointsStatement := by
  intro K _hK ω
  have h := Reuse.RTW075.segment_path K (windingBase K ω)
  exact ⟨h.1, h.2.1, h.2.2.1.trans (congrArg some (windingEndpoint_eq_base K ω).symm)⟩

theorem windingEndpoint_projection (K : ℕ) (ω : WindingSeed K) :
    project K (windingEndpoint K ω) = project K (windingBase K ω 0) := by
  rw [windingEndpoint_eq_base]
  apply congrArg Cell.mk
  funext i
  fin_cases i <;> simp [windingBase, intCoord, ofInt, position]

theorem windingEndpoint_ne (K : ℕ) (hK : 0 < K) (ω : WindingSeed K) :
    windingBase K ω 0 ≠ windingEndpoint K ω := by
  intro he
  have h := congrArg (fun z => intCoord z 0) he
  simp [windingEndpoint, windingBase, intCoord, ofInt] at h
  omega

theorem project_arc_mem {K : ℕ} {W : List Vertex} {a b : Vertex}
    (hh : W.head? = some a) (ht : W.getLast? = some b) (hne : a ≠ b)
    (hproj : project K a = project K b) :
    ∀ z ∈ W, project K z ∈ W.dropLast.map (project K) := by
  have hlen : 1 < W.length := by
    cases W with
    | nil => simp at hh
    | cons x t =>
      cases t with
      | nil => simp only [List.head?_cons, Option.some.injEq] at hh
               simp only [List.getLast?_singleton, Option.some.injEq] at ht
               exact (hne (hh.symm.trans ht)).elim
      | cons y t => simp only [List.length_cons]; omega
  have ha : a ∈ W.dropLast := by
    have h := List.head?_dropLast (xs := W)
    rw [ite_eq_left hlen, hh] at h
    exact List.mem_of_mem_head? (h ▸ (by simp : a ∈ (some a : Option Vertex)))
  obtain ⟨P, hP⟩ := List.getLast?_eq_some_iff.mp ht
  intro z hz
  rw [hP] at hz
  rcases List.mem_append.mp hz with hz | hz
  · apply List.mem_map.mpr
    refine ⟨z, ?_, rfl⟩
    simpa only [hP, List.dropLast_concat] using hz
  · have he : z = b := List.mem_singleton.mp hz
    subst z
    exact List.mem_map.mpr ⟨a, ha, hproj⟩

theorem windingLiftAdmissibility_v2 : WindingLiftAdmissibilityStatementV2 := by
  intro K hK B ω hp
  let A := project K ⁻¹' B
  let a := windingBase K ω 0
  let b := windingEndpoint K ω
  have hends := windingLiftEndpoints_v2 K hK ω
  have hproj : project K a = project K b := (windingEndpoint_projection K ω).symm
  have hnom : ∀ z ∈ windingLift K ω, project K z ∈ winding K ω :=
    project_arc_mem hends.2.1 hends.2.2 (windingEndpoint_ne K (by omega) ω) hproj
  have hc : ∀ z ∈ windingLift K ω, z ∈ A → (component 1 A z).Finite ∧
      a ∈ exterior (component 1 A z) ∧ b ∈ exterior (component 1 A z) := by
    intro z hz hzA
    let C := component 1 B (project K z)
    have hmet : C ∈ metComponents B (winding K ω) :=
      Reuse.RTW071.component_mem_metComponents (hnom z hz) hzA
    obtain ⟨hfin, hsmall⟩ := hp.1 C hmet
    have hcard : C.ncard < K := hsmall.trans_le (Nat.div_le_self K 20)
    have hD : isComponent 1 (project K ⁻¹' C) (component 1 A z) := by
      refine ⟨z, Reuse.RTW071.reaches_refl hzA, ?_⟩
      exact (Reuse.RTW071.lift_field_component_eq (K := K) (B := B) (x := z)
        (by omega) hzA).symm
    have hf : (component 1 A z).Finite := by
      have h := Reuse.RTW071.finite_lift_component (by omega : 2 < K) hfin hcard z
      rwa [Reuse.RTW071.lift_field_component_eq (K := K) (B := B) (x := z)
        (by omega) hzA] at h
    have hfill := hp.2 C hmet (component 1 A z) hD
    have hext : ∀ u : Vertex, project K u = project K a → u ∈ exterior (component 1 A z) := by
      intro u hu
      by_contra he
      exact hfill ⟨u, he, hu⟩
    exact ⟨hf, hext a rfl, hext b hproj.symm⟩
  refine ⟨?_, ?_, hc⟩
  · intro ha
    have hext := (hc a (List.mem_of_head? hends.2.1) ha).2.1
    exact hext.1 (Reuse.RTW071.reaches_refl ha)
  · intro hb
    have hext := (hc b (List.mem_of_getLast? hends.2.2) hb).2.2
    exact hext.1 (Reuse.RTW071.reaches_refl hb)

theorem windingDetourTerminationFromLifts_v2 : WindingDetourTerminationStatement :=
  windingDetourTermination_v2 windingLiftAdmissibility_v2 windingLiftEndpoints_v2

end SFLean.Full.Routes.Fix
