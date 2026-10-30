module

public import SFLean.W.FKW3.TransitionCore

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.FKW3

open SFLean.Full.Contrib.FKP SFLean.Full.W.CC01.CFK

theorem innerTransition_tendsto {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {V : ℕ → Set R3} {b : ℕ → ℝ} (hE : InteriorExhaustion N U a V b)
    (t : ℝ) (ht : 0 < t) (f : containerSpace N U a) :
    Tendsto (fun n => innerTransition N (V n) (b n) (hE.1 n).1 (hE.1 n).2.1 t
      (f : ContainerL2 N)) atTop (𝓝 (transition N U a hU hb t f : ContainerL2 N)) := by
  let A (n : ℕ) : containerSpace N U a →L[ℂ] ContainerL2 N :=
    (innerTransition N (V n) (b n) (hE.1 n).1 (hE.1 n).2.1 t).comp
      (containerSpace N U a).subtypeL
  let B : containerSpace N U a →L[ℂ] ContainerL2 N :=
    (containerSpace N U a).subtypeL.comp (transition N U a hU hb t)
  have hLip (n : ℕ) : LipschitzWith 1 (A n) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
    exact innerTransition_contraction N (V n) (b n) (hE.1 n).1 (hE.1 n).2.1 t _
  let S : Set (containerSpace N U a) :=
    {f | Tendsto (fun n => A n f) atTop (𝓝 (B f))}
  have hclosed : IsClosed S :=
    (LipschitzWith.uniformEquicontinuous _ 1 hLip).equicontinuous.isClosed_setOfPred_tendsto
      B.continuous
  let J := formEmbedding N U a
  have hQclosed : IsClosed {v : formSubmodule N U a | J v ∈ S} :=
    hclosed.preimage J.continuous
  have hcore : {v : formSubmodule N U a | (v : ContainerJet N) ∈ containerSmoothJets N U a} ⊆
      {v | J v ∈ S} := by
    intro v hv
    exact smoothJet_innerTransition_tendsto hU hb hE v hv t ht
  have hQ (v : formSubmodule N U a) : J v ∈ S :=
    hQclosed.closure_subset_iff.mpr hcore (smooth_form_dense N U a v)
  exact hclosed.closure_subset_iff.mpr (range_subset_iff.mpr hQ) (formEmbedding_dense N U a f)

end SFLean.Full.W.FKW3
