module

public import SFLean.Full.Thermal.Spatial.QuantumLeaves
public import SFLean.W.THW019.FormLinearity
public import SFLean.W.THW059.Transport

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THX013

open Thermal.Energy Thermal.Spatial

def outsideScalars (g : Geometry) (A : Finset Site) (n : ℕ) :
    Submodule ℂ (Scalar g n) where
  carrier := {f | ∀ᵐ X ∂configLaw g n,
    f X ≠ 0 → ∀ i, X i ∉ centralRegion g A (1/4)}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (configLaw g n)] with X hX
    intro hne
    exact (hne hX).elim
  add_mem' := by
    intro f h hf hh
    filter_upwards [hf, hh, Lp.coeFn_add f h] with X hfX hhX hsum hne
    by_cases hf0 : f X = 0
    · apply hhX
      intro hh0
      apply hne
      rw [hsum]
      change f X + h X = 0
      rw [hf0, hh0, add_zero]
    · exact hfX hf0
  smul_mem' := by
    intro c f hf
    filter_upwards [hf, Lp.coeFn_smul c f] with X hfX hsmul hne
    apply hfX
    intro hf0
    apply hne
    simp [hsmul, hf0]

def outsideFormScalars (g : Geometry) (r : ℝ) (A : Finset Site) (n : ℕ) :
    Submodule ℂ (Scalar g n) :=
  (THW019.formSubmodule g r n univ true).map
    (LinearMap.fst ℂ (Scalar g n) (Direction n → Scalar g n)) ⊓ outsideScalars g A n

theorem inner_map_on_submodule {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : Submodule ℂ E) (U : E →L[ℂ] F)
    (hnorm : ∀ x ∈ S, ‖U x‖ = ‖x‖) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    inner ℂ (U x) (U y) = inner ℂ x y := by
  let V : S →ₗᵢ[ℂ] F :=
    { toLinearMap := U.toLinearMap.comp S.subtype
      norm_map' := fun z => hnorm z z.property }
  exact V.inner_map_map ⟨x, hx⟩ ⟨y, hy⟩

theorem fillingIsometry_of_fillingMap (p : Parameters) (A : Finset Site) (k : ℕ)
    (ψ : Jet p.geometry k) (hmap : FillingMapStatement p A k ψ) :
    FillingIsometryStatement p A k ψ := by
  intro hψ hnψ hsψ hr n ρ hρ hk he hsρ
  obtain ⟨U, _, hU⟩ := hmap hψ hnψ hsψ hr n
  let S := outsideFormScalars p.geometry (radius p) A n
  have hnorm : ∀ f ∈ S, ‖U f‖ = ‖f‖ := by
    intro f hf
    obtain ⟨u, hu, huf⟩ := Submodule.mem_map.mp hf.1
    have hu' : u ∈ formDomain p.geometry (radius p) n univ true := hu
    change u.1 = f at huf
    obtain ⟨v, _, hvs, hvn, _⟩ := hU u hu' (huf.symm ▸ hf.2)
    rw [← huf, ← hvs]
    exact hvn
  have hmem : ∀ i, 0 < ρ.weight i → (ρ.vector i).1 ∈ S := by
    intro i hi
    constructor
    · exact Submodule.mem_map.mpr ⟨ρ.vector i, (hρ.2.2.1 i hi).1, rfl⟩
    · exact THW059.spectral_support_of_positionLaw ρ
        (fun X => ∀ j, X j ∉ centralRegion p.geometry A (1/4)) hsρ i hi
  have htargets : ∀ i, ∃ v : Jet p.geometry (n+k), 0 < ρ.weight i →
      v ∈ formDomain p.geometry (radius p) (n+k) univ true ∧
      v.1 = U (ρ.vector i).1 ∧ ‖v.1‖ = 1 ∧
      kinetic v = kinetic (ρ.vector i) + kinetic ψ := by
    intro i
    by_cases hi : 0 < ρ.weight i
    · obtain ⟨v, hv, hvs, hvn, hvk⟩ :=
        hU (ρ.vector i) (hρ.2.2.1 i hi).1 (hmem i hi).2
      refine ⟨v, fun _ => ⟨hv, hvs, hvn.trans (hρ.2.2.1 i hi).2, ?_⟩⟩
      simpa [(hρ.2.2.1 i hi).2] using hvk
    · exact ⟨0, fun h => (hi h).elim⟩
  choose v hv using htargets
  apply THW059.spectral_filling_transport ρ v hρ hk he
  · intro i hi
    exact ⟨(hv i hi).1, (hv i hi).2.2.1⟩
  · intro i j hi hj hij
    rw [(hv i hi).2.1, (hv j hj).2.1,
      inner_map_on_submodule S U hnorm (hmem i hi) (hmem j hj)]
    exact hρ.2.2.2 i j hi hj hij
  · intro i hi
    exact (hv i hi).2.2.2

theorem fillingIsometry_vacuum (p : Parameters) (A : Finset Site)
    (ψ : Jet p.geometry 0) : FillingIsometryStatement p A 0 ψ := by
  intro _ _ _ _ n ρ hρ hk he _
  refine ⟨ρ, hρ, hk, he, rfl, ?_⟩
  simp [kinetic, Direction]

end SFLean.Full.W.THX013
