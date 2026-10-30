module

public import SFLean.Full.Contrib.CC01.Model.Route.Coding
public import SFLean.W.RTW079.Budget
public import SFLean.W.RTW113.Components

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.Routes

theorem mem_cubeCells_iff {H : ℕ} {x z : Vertex} : z ∈ cubeCells H x ↔ z ∈ cube H x := by
  constructor
  · intro h
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
    intro i
    change intCoord x i ≤ intCoord x i + (t i).val ∧
      intCoord x i + (t i).val < intCoord x i + H
    have ht := (t i).isLt
    omega
  · exact SFLean.Full.W.RTW005.mem_cubeCells

theorem budget_explored_near {n : ℕ} {B : Set Vertex} {P : List Vertex}
    (hb : budgetOK n B P) : explored B P ⊆ near (Nat.sqrt n+1) (cells P) := by
  intro z hz
  rcases hz with hz | ⟨y, hy, hzy⟩
  · exact ⟨z, hz, by simp [SFLean.Full.W.RTW071.dist_self]⟩
  · obtain ⟨C, hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hC, hyC⟩ := Set.mem_iUnion.mp hy
    obtain ⟨a, ha, haB, heC⟩ := (SFLean.Full.W.RTW079.met_component_iff B P C).mp hC
    have haC : a ∈ C := by
      rw [heC]
      exact SFLean.Full.W.RTW071.reaches_refl haB
    have hd := SFLean.Full.W.RTW079.finite_connected_span C (hb.1 C hC)
      (SFLean.Full.W.RTW079.met_connected hC) hyC haC
    have hs := SFLean.Full.W.RTW079.budget_component_size hb hC
    refine ⟨a, ha, ?_⟩
    have ht := SFLean.Full.W.RTW079.dist_triangle z y a
    omega

def restrictCube (H : ℕ) (x : Vertex) (B : Finset Vertex) : Finset Vertex :=
  B ∩ cubeCells H x

theorem restrictCube_rare (H : ℕ) (x : Vertex) (β : Measure (Finset Vertex))
    (p : ℝ) (hβ : SFLean.Skeleton.RareEnvironment β p) :
    SFLean.Skeleton.RareEnvironment (β.map (restrictCube H x)) p := by
  intro F
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  have hsub : restrictCube H x ⁻¹' {B | F ⊆ B} ⊆ {B | F ⊆ B} := by
    intro B hB v hv
    exact (Finset.mem_inter.mp (hB hv)).1
  exact (measure_mono hsub).trans (hβ F)

theorem restrictCube_support (H : ℕ) (x : Vertex) (β : Measure (Finset Vertex)) :
    ∀ᵐ B ∂β.map (restrictCube H x), B ⊆ cubeCells H x := by
  rw [ae_map_iff (measurable_of_countable _).aemeasurable MeasurableSet.of_discrete]
  exact Filter.Eventually.of_forall fun _ => Finset.inter_subset_right

theorem router_eq_of_restricted_acceptance (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (B : Finset Vertex) (ω : AreaSeed H) (P : List Vertex)
    (hP : areaRouter H x (restrictCube H x B) ω = some P) :
    areaRouter H x B ω = areaRouter H x (restrictCube H x B) ω := by
  have hb : budgetOK (H/64) (restrictCube H x B) (polygon H x ω) := by
    by_contra h
    simp [areaRouter, h] at hP
  have hf := router_facts.2.1 H hH x ω
  have hc := (hf.2 _ _ hP).2.2.2.2.2
  apply SFLean.Full.W.RTW113.router_eq_of_agreement hf.1
  intro z hz
  have hzCube : z ∈ cubeCells H x :=
    mem_cubeCells_iff.mpr (hc (budget_explored_near hb hz))
  change z ∈ restrictCube H x B ↔ z ∈ B
  simp only [restrictCube, Finset.mem_inter, hzCube, and_true]

theorem rejection_subset (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex) (B : Finset Vertex) :
    {ω | areaRouter H x B ω = none} ⊆
      {ω | areaRouter H x (restrictCube H x B) ω = none} := by
  intro ω hω
  cases he : areaRouter H x (restrictCube H x B) ω with
  | none => exact he
  | some P =>
    have hh := router_eq_of_restricted_acceptance H hH x B ω P he
    rw [hω, he] at hh
    cases hh

theorem router_restrictCube (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (B : Finset Vertex) (ω : AreaSeed H) :
    areaRouter H x B ω = areaRouter H x (restrictCube H x B) ω := by
  cases he : areaRouter H x (restrictCube H x B) ω with
  | some P => simpa only [he] using router_eq_of_restricted_acceptance H hH x B ω P he
  | none =>
    cases hf : areaRouter H x B ω with
    | none => rfl
    | some P =>
      have hb : budgetOK (H/64) B (polygon H x ω) := by
        by_contra h
        simp [areaRouter, h] at hf
      have hr := router_facts.2.1 H hH x ω
      have hc := (hr.2 _ _ hf).2.2.2.2.2
      have heq : areaRouter H x (restrictCube H x B) ω = areaRouter H x B ω := by
        apply SFLean.Full.W.RTW113.router_eq_of_agreement hr.1
        intro z hz
        have hzCube := mem_cubeCells_iff.mpr (hc (budget_explored_near hb hz))
        change z ∈ B ↔ z ∈ restrictCube H x B
        simp only [restrictCube, Finset.mem_inter, hzCube, and_true]
      rw [he, hf] at heq
      cases heq

end SFLean.Full.Contrib.CC01.Model.Route
