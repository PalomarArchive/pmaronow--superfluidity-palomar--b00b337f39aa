module

public import SFLean.Full.Response.BlockOperatorNodes
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.Algebra.Module.LinearPMap

@[expose] public section

/-! A symmetric relation with dense domain has an operator graph as its closure. -/

open Set

namespace SFLean.Full.W.WRX002

open SFLean.Full.Response

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Symmetry extends to the closure in its first pair of arguments. -/
theorem symmetricRelation_closure_left {G : Set (H × H)}
    (hs : SymmetricRelation H G) (p : H × H) (hp : p ∈ closure G)
    (q : H × H) (hq : q ∈ G) :
    inner ℂ p.2 q.1 = inner ℂ p.1 q.2 := by
  have hc : IsClosed {x : H × H | inner ℂ x.2 q.1 = inner ℂ x.1 q.2} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  exact closure_minimal (fun x hx => hs x.1 x.2 hx q.1 q.2 hq) hc hp

/-- Density excludes any nonzero vector over zero in the closed relation. -/
theorem closure_vertical_zero {G : Set (H × H)}
    (hs : SymmetricRelation H G) (hd : Dense (Prod.fst '' G))
    (p : H × H) (hp : p ∈ closure G) (hzero : p.1 = 0) : p.2 = 0 := by
  apply hd.eq_zero_of_inner_left ℂ
  rintro f ⟨q, hq, rfl⟩
  simpa only [hzero, inner_zero_left] using symmetricRelation_closure_left hs p hp q hq

theorem GraphClosureOperatorStatement_holds :
    SFLean.Full.Response.GraphClosureOperatorStatement H := by
  intro G ⟨V, hV⟩ hs hd
  have hz (p : H × H) (hp : p ∈ V.topologicalClosure) (hzero : p.1 = 0) : p.2 = 0 := by
    have hp' : p ∈ closure G := by
      simpa only [← SetLike.mem_coe, Submodule.topologicalClosure_coe, hV] using hp
    exact closure_vertical_zero hs hd p hp' hzero
  refine ⟨V.topologicalClosure.toLinearPMap, ?_⟩
  rw [Submodule.toLinearPMap_graph_eq _ hz, Submodule.topologicalClosure_coe, hV]

end SFLean.Full.W.WRX002
