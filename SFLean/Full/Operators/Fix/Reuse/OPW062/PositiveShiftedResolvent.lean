module

public import SFLean.Full.Operators.Fix.Reuse.OPW062.Solve
public import SFLean.Full.Operators.Fix.Reuse.OPW062.Embedding

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.Operators.Fix.Reuse.OPW062

open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

theorem PositiveShiftedResolventStatement_holds :
    SFLean.Full.Operators.PositiveShiftedResolventStatement (H := H) (ι := ι) := by
  intro D q b hq hb hK
  obtain ⟨Q, rfl⟩ := hq.2.1
  let : CompleteSpace Q := hq.1.completeSpace_coe
  obtain ⟨c, δ, M, hc, hδ, hM, hbounds⟩ := positive_shift (Q : Set _) q hq
  let B := shiftedPair Q q b hb c
  have hs (u v : Q) : B u v = star (B v u) := shiftedPair_symm Q q b hb c u v
  have hl (u : Q) : δ * ‖u‖ ^ 2 ≤ (B u u).re := by
    simpa only [B, shiftedPair_diagonal, Complex.ofReal_re, Submodule.norm_coe] using
      (hbounds u u.property).1
  have hu (u : Q) : (B u u).re ≤ M * ‖u‖ ^ 2 := by
    simpa only [B, shiftedPair_diagonal, Complex.ofReal_re, Submodule.norm_coe] using
      (hbounds u u.property).2
  let j := scalarToPhysical Q
  obtain ⟨S, hS⟩ := solve_positive_pair B hs hδ hM.le hl hu j
  let R := j.comp S
  have hprops := pair_resolvent_properties B hs
    (fun u => (mul_nonneg hδ.le (sq_nonneg ‖u‖)).trans (hl u)) j S hS
    (scalarToPhysical_injective Q hq.2.2.1) (scalarToPhysical_dense Q)
  refine ⟨c, hc, R, ?_, ?_, hprops⟩
  · refine ⟨‖S‖ + 1, by positivity, ?_⟩
    intro f
    refine ⟨(S f : FormJet H ι), (S f).property, rfl, ?_, ?_⟩
    · exact (S.le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))
    · intro v hv
      exact hS f ⟨v, hv⟩
  · obtain ⟨Q', hQ', hk⟩ := hK
    have hQQ : Q' = Q := SetLike.coe_injective hQ'
    subst Q'
    exact (scalarToPhysical_compact Q hk).comp_clm S

end SFLean.Full.Operators.Fix.Reuse.OPW062
