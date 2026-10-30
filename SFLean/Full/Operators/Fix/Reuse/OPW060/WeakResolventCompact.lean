module

public import SFLean.Full.Operators.Representation
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

/-! Compactness of a weak resolvent from bounded form-domain lifts. -/

noncomputable section
set_option autoImplicit false

open Set

namespace SFLean.Full.Operators.Fix.Reuse.OPW060

open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι]

theorem WeakResolventCompactStatement_holds :
    SFLean.Full.Operators.WeakResolventCompactStatement (H := H) (ι := ι) := by
  rintro D b c R ⟨Q, hQ, hcompact⟩ ⟨C, hC, hR⟩
  let S : Q →L[ℂ] H :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => H) none).comp Q.subtypeL
  let T : physicalSpace D →L[ℂ] H := (physicalSpace D).subtypeL.comp R
  have hS : IsCompactOperator S := hcompact
  have hT : IsCompactOperator T := by
    apply (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap
      (zero_lt_one : (0 : ℝ) < 1)).2
    obtain ⟨K, hK, hSK⟩ := hS.image_closedBall_subset_compact C
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu, hs, hbound, _⟩ := hR f
    have huQ : u ∈ Q := by
      change u ∈ (Q : Set (FormJet H ι))
      rwa [hQ]
    apply hSK
    refine ⟨⟨u, huQ⟩, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hf' : ‖f‖ ≤ 1 := by simpa using hf
      exact hbound.trans (mul_le_of_le_one_right hC.le hf')
    · change scalar u = (R f : H)
      exact hs
  exact hT.codRestrict (fun f => (R f).property)
    (Submodule.isClosed_topologicalClosure _)

end SFLean.Full.Operators.Fix.Reuse.OPW060
