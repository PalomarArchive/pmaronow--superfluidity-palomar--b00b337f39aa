module

public import SFLean.Full.Response.BlockOperatorNodes
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.MetricSpace.Antilipschitz

@[expose] public section

/-! The two imaginary shifted ranges criterion for a closed symmetric operator. -/

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.WRX003

open Set SFLean.Full.Response

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The positive imaginary shift, parametrized by a linear relation. -/
def positiveShift (G : Submodule ℂ (H × H)) : G →L[ℂ] H :=
  (ContinuousLinearMap.snd ℂ H H + Complex.I • ContinuousLinearMap.fst ℂ H H).comp
    G.subtypeL

theorem positiveShift_apply (G : Submodule ℂ (H × H)) (p : G) :
    positiveShift G p = p.val.2 + Complex.I • p.val.1 := rfl

theorem symmetric_inner_im_zero (G : Submodule ℂ (H × H))
    (hs : SymmetricRelation H (G : Set (H × H))) (p : G) :
    (inner ℂ p.val.2 p.val.1).im = 0 := by
  have he := congrArg Complex.im (hs _ _ p.property _ _ p.property)
  have hc := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) p.val.2 p.val.1)
  simp only [Complex.conj_im] at hc
  linarith

theorem positiveShift_norm_sq (G : Submodule ℂ (H × H))
    (hs : SymmetricRelation H (G : Set (H × H))) (p : G) :
    ‖positiveShift G p‖ ^ 2 = ‖p.val.2‖ ^ 2 + ‖p.val.1‖ ^ 2 := by
  rw [positiveShift_apply, norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul,
    Complex.norm_I]
  simp [symmetric_inner_im_zero G hs p]

theorem positiveShift_norm_bound (G : Submodule ℂ (H × H))
    (hs : SymmetricRelation H (G : Set (H × H))) (p : G) :
    ‖p‖ ≤ ‖positiveShift G p‖ := by
  have he := positiveShift_norm_sq G hs p
  change max ‖p.val.1‖ ‖p.val.2‖ ≤ ‖positiveShift G p‖
  apply max_le
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖p.val.2‖]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖p.val.1‖]

/-- Closedness and symmetry turn a dense positive shifted range into a full range. -/
theorem positiveShift_surjective [CompleteSpace H] (G : Submodule ℂ (H × H))
    (hclosed : IsClosed (G : Set (H × H)))
    (hs : SymmetricRelation H (G : Set (H × H)))
    (hd : Dense {f | ∃ g h, (g, h) ∈ G ∧ f = h + Complex.I • g}) :
    Function.Surjective (positiveShift G) := by
  let : CompleteSpace G := hclosed.isComplete.completeSpace_coe
  have ha : AntilipschitzWith 1 (positiveShift G) :=
    (positiveShift G).antilipschitz_of_bound (fun p => by
      simpa only [NNReal.coe_one, one_mul] using positiveShift_norm_bound G hs p)
  have hr : IsClosed (range (positiveShift G)) :=
    ha.isClosed_range (positiveShift G).uniformContinuous
  have hd' : Dense (range (positiveShift G)) := by
    apply hd.mono
    rintro f ⟨g, h, hgh, rfl⟩
    exact ⟨⟨(g, h), hgh⟩, rfl⟩
  intro f
  have hf : f ∈ closure (range (positiveShift G)) := hd' f
  rwa [hr.closure_eq] at hf

/-- The two shifted ranges determine the adjoint linear relation. -/
theorem adjointRelation_eq_of_shifted_ranges (G : Submodule ℂ (H × H))
    (hs : SymmetricRelation H (G : Set (H × H)))
    (hp : Function.Surjective (positiveShift G))
    (hm : Dense {f | ∃ g h, (g, h) ∈ G ∧ f = h - Complex.I • g}) :
    G.adjoint = G := by
  have hle : G ≤ G.adjoint := by
    intro p hmem
    rw [Submodule.mem_adjoint_iff]
    intro a b hab
    exact sub_eq_zero.mpr (hs a b hab p.1 p.2 hmem)
  apply le_antisymm ?_ hle
  intro p hmem
  obtain ⟨q, hq⟩ := hp (p.2 + Complex.I • p.1)
  change q.val.2 + Complex.I • q.val.1 = p.2 + Complex.I • p.1 at hq
  let r : H × H := p - q.val
  have hr : r ∈ G.adjoint := G.adjoint.sub_mem hmem (hle q.property)
  have hshift : r.2 = -Complex.I • r.1 := by
    change p.2 - q.val.2 = -Complex.I • (p.1 - q.val.1)
    calc
      _ = (q.val.2 + Complex.I • q.val.1 - Complex.I • p.1) - q.val.2 := by
        rw [hq, add_sub_cancel_right]
      _ = _ := by rw [neg_smul, smul_sub]; abel
  have hz : r.1 = 0 := by
    apply hm.eq_zero_of_inner_right ℂ
    rintro f ⟨a, b, hab, rfl⟩
    have he := (Submodule.mem_adjoint_iff G r).mp hr a b hab
    simpa only [hshift, inner_smul_right, inner_sub_left, inner_smul_left,
      Complex.conj_I] using he
  have hrzero : r = 0 := by
    apply Prod.ext hz
    change r.2 = 0
    rw [hshift, hz, smul_zero]
  have hpq : p = q.val := sub_eq_zero.mp hrzero
  rw [hpq]
  exact q.property

/-- Equality with the adjoint relation forces an operator's domain to be dense. -/
theorem dense_domain_of_graph_adjoint_eq [CompleteSpace H] (A : H →ₗ.[ℂ] H)
    (hgraph : A.graph.adjoint = A.graph) : Dense (A.domain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx
  have hmem : (0, x) ∈ A.graph.adjoint := by
    rw [Submodule.mem_adjoint_iff]
    intro a b hab
    simp only [inner_zero_right, zero_sub, neg_eq_zero]
    exact hx a (LinearPMap.mem_domain_of_mem_graph hab)
  rw [hgraph] at hmem
  exact A.graph_fst_eq_zero_snd hmem rfl

/-- Lemma `lem:id-blocks` (3): the closed symmetric two-resolvent criterion. -/
theorem ResolventSelfAdjointStatement_holds [CompleteSpace H] :
    SFLean.Full.Response.ResolventSelfAdjointStatement H := by
  intro A hclosed hs hd
  have hp := positiveShift_surjective A.graph hclosed hs hd.1
  have hgraph := adjointRelation_eq_of_shifted_ranges A.graph hs hp hd.2
  have hdom := dense_domain_of_graph_adjoint_eq A hgraph
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hdom, hgraph]

end SFLean.Full.W.WRX003
