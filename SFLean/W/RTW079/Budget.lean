module

public import SFLean.W.RTW079.Shells
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

noncomputable section
open scoped Classical BigOperators
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW079

theorem met_component_iff (B : Set Vertex) (P : List Vertex) (C : Set Vertex) :
    C ∈ metComponents B P ↔ ∃ x ∈ P, x ∈ B ∧ C = component 1 B x := by
  simp only [metComponents, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨hx, hB⟩, rfl⟩
    exact ⟨x, hx, hB, rfl⟩
  · rintro ⟨x, hx, hB, rfl⟩
    exact ⟨x, ⟨hx, hB⟩, rfl⟩

theorem met_connected {B : Set Vertex} {P : List Vertex} {C : Set Vertex}
    (hC : C ∈ metComponents B P) : connected 1 C := by
  obtain ⟨x, _, hx, rfl⟩ := (met_component_iff B P C).1 hC
  exact component_connected hx

theorem shell_good {B C : Set Vertex} (hC : isComponent 1 B C) : shell C ⊆ Bᶜ := by
  obtain ⟨x, hx, rfl⟩ := hC
  rintro z ⟨hz, y, hy, hdist⟩ hzB
  apply hz.1
  have hyB : y ∈ B := component_subset B x hy
  refine reaches_trans hy ⟨hyB, hzB, .single ⟨hyB, hzB, ?_, ?_⟩⟩
  · intro he
    subst z
    simp [dist_refl] at hdist
  · simpa only [dist_symm] using hdist.le

theorem met_shell_good {B : Set Vertex} {P : List Vertex} {C : Set Vertex}
    (hC : C ∈ metComponents B P) : shell C ⊆ Bᶜ := by
  obtain ⟨x, _, hx, rfl⟩ := (met_component_iff B P C).1 hC
  exact shell_good ⟨x, hx, rfl⟩

theorem finite_connected_span (C : Set Vertex) (hfin : C.Finite) (hc : connected 1 C)
    {x y : Vertex} (hx : x ∈ C) (hy : y ∈ C) :
    SFLean.Full.Routes.dist x y ≤ C.ncard - 1 := by
  letI : Fintype C := hfin.fintype
  let G : SimpleGraph C := {
    Adj := fun u v => rangeAdj 1 u.val v.val
    symm := ⟨by
      intro a b h
      exact ⟨h.1.symm, by simpa only [dist_symm] using h.2⟩⟩
    loopless := ⟨fun a h => h.1 rfl⟩ }
  let retract : Vertex → C := fun z => if hz : z ∈ C then ⟨z, hz⟩ else ⟨x, hx⟩
  have hG : G.Preconnected := by
    intro a b
    apply (SimpleGraph.reachable_iff_reflTransGen a b).2
    have h := (hc.2 a.val a.property b.val b.property).2.2
    have hmap := Relation.ReflTransGen.lift retract
      (p := G.Adj) (fun u v huv => by
        change rangeAdj 1 (retract u).val (retract v).val
        simpa only [retract, dif_pos huv.1, dif_pos huv.2.1] using huv.2.2)
      a.val b.val h
    simpa only [Function.onFun, retract, dif_pos a.property, dif_pos b.property] using hmap
  have hcard : Fintype.card C = C.ncard := Set.fintypeCard_eq_ncard C
  have hpos : 1 ≤ C.ncard := (Set.ncard_pos hfin).2 ⟨x, hx⟩
  apply (dist_le_iff x y _).2
  intro i
  have hi := OAI.HardSphere.Lattice.connected_coordinate_span G hG
    (fun z => vertexEquiv z.val) 1 (fun u v huv j => by
      have hu := (dist_le_iff u.val v.val 1).1 huv.2 j
      change |intCoord u.val j - intCoord v.val j| ≤ (1 : ℤ)
      simpa only [Int.natCast_natAbs, Nat.cast_one] using
        (show ((intCoord u.val j - intCoord v.val j).natAbs : ℤ) ≤ 1 by exact_mod_cast hu))
    ⟨x, hx⟩ ⟨y, hy⟩ i
  change |intCoord x i - intCoord y i| ≤ (1 : ℤ)*(Fintype.card C-1) at hi
  rw [hcard, one_mul] at hi
  have hcast : ((C.ncard-1 : ℕ) : ℤ) = (C.ncard : ℤ)-1 := by omega
  rw [← hcast] at hi
  exact_mod_cast (show ((intCoord x i - intCoord y i).natAbs : ℤ) ≤ (C.ncard-1 : ℕ) by
    simpa only [Int.natCast_natAbs] using hi)

theorem budget_component_size {n : ℕ} {B : Set Vertex} {P : List Vertex}
    (hbudget : budgetOK n B P) {C : Set Vertex} (hC : C ∈ metComponents B P) :
    C.ncard ≤ Nat.sqrt n := by
  apply Nat.le_sqrt'.2
  exact (Finset.single_le_sum (fun D _ => Nat.zero_le (D.ncard^2)) hC).trans hbudget.2

theorem budget_shell_near {n : ℕ} {B : Set Vertex} {P : List Vertex}
    (hbudget : budgetOK n B P) {C : Set Vertex} (hC : C ∈ metComponents B P)
    {z : Vertex} (hz : z ∈ shell C) : z ∈ near (Nat.sqrt n+1) (cells P) := by
  obtain ⟨a, ha, haB, heC⟩ := (met_component_iff B P C).1 hC
  have haC : a ∈ C := by rw [heC]; exact reaches_refl haB
  obtain ⟨_, b, hb, hzb⟩ := hz
  have hd := finite_connected_span C (hbudget.1 C hC) (met_connected hC) hb haC
  have hs := budget_component_size hbudget hC
  refine ⟨a, ha, ?_⟩
  have ht := dist_triangle z b a
  omega

theorem support_near {n : ℕ} {B : Set Vertex} {P Q : List Vertex}
    (hbudget : budgetOK n B P)
    (hsupport : ∀ z ∈ Q, z ∈ P ∨ ∃ C ∈ metComponents B P, z ∈ shell C) :
    cells Q ⊆ near (Nat.sqrt n+1) (cells P) := by
  intro z hz
  rcases hsupport z hz with hzP | ⟨C, hC, hzC⟩
  · exact ⟨z, hzP, by simp [dist_refl]⟩
  · exact budget_shell_near hbudget hC hzC

end SFLean.Full.W.RTW079
